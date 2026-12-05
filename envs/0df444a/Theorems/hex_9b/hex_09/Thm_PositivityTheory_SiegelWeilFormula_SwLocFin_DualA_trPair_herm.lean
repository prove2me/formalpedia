-- Prove2me | Theorems.hex_9b.hex_09.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_trPair_herm
-- name    : PositivityTheory.SiegelWeilFormula.SwLocFin.DualA.trPair_herm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T23:13:47.173405+00:00
-- url     : https://prove2.me/theorems/9b09fe87-c57e-5c9f-8086-32f582fa3d10
-- title:
--   Dual A: tr Pair herm
-- statement:
--   The Dual A construction uses the tr Pair herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalCharacterIntegrals/AnnihilatorDuality.lean#L171-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalCharacterIntegrals/AnnihilatorDuality.lean#L171-L185

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Definitions.hex_a9.hex_c8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_AnnihilatorDuality
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin PositivityTheory.SiegelWeilFormula.SwLocFin.DualA
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc Filter Topology
open scoped TensorProduct Matrix
set_option linter.unusedSectionVars false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {v : HeightOneSpectrum (𝓞 F)}

theorem PositivityTheory.SiegelWeilFormula.SwLocFin.DualA.trPair_herm {n : ℕ} (σ : E →ₐ[F] E) (hσ : ∀ x, σ (σ x) = x) (X D : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E))
    (hD : D ∈ HermR (Fv F v) σ n) :
    trPair (Fv F v) (X + (X.map (sigR (Fv F v) σ))ᵀ) D =
      Algebra.trace (Fv F v) (Fv F v ⊗[F] E) (∑ a, ∑ c, X a c * D c a) := by sorry
