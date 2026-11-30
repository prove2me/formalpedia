-- Prove2me | Theorems.hex_69.hex_1a.Thm_GlobalTheory_Grow_absFin_le_coord
-- name    : GlobalTheory.Grow.absFin_le_coord
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:39:20.897462+00:00
-- url     : https://prove2.me/theorems/691a9535-51cc-531d-b811-ac6b05fbf2a7
-- title:
--   Grow: abs Fin le coord
-- statement:
--   The Grow construction uses the abs Fin le coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/ExistsFinNormComparison.lean#L18-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/ExistsFinNormComparison.lean#L18-L29

import Mathlib
import Definitions.hex_74.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsModGrowthExpLeNormInfPow
import Definitions.hex_e3.hex_53.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsFinNormComparison
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Grow
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta
open GlobalTheory.AdelicU (absFin absBar finEmb FvBar compFin compInf htFin htInf normFin)
open GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies (infHt finHt finNorm finCoord)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {ι : Type} [Fintype ι]
  (b : Module.Basis ι F E)

theorem GlobalTheory.Grow.absFin_le_coord (v : HeightOneSpectrum (𝓞 F)) (y : Fv F v ⊗[F] E) {K c : ℝ≥0}
    (hK : ∀ k, absFin F v ((1 : Fv F v) ⊗ₜ[F] b k) ≤ K)
    (hc : ∀ k, ‖(Algebra.TensorProduct.basis (Fv F v) b).repr y k‖₊ ≤ c) : absFin F v y ≤ K * c := by sorry
