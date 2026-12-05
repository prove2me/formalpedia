-- Prove2me | Theorems.hex_b2.hex_ac.Thm_P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_gramR_mem__7aefb35ac2b8
-- name    : P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_gramR_mem__7aefb35ac2b8
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:15:12.400613+00:00
-- url     : https://prove2.me/theorems/b2acd227-e638-5d76-a98a-d16dcec63f47
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Sw Loc Fin Dual A gram R mem  7aefb35ac2b8: P2 M Positivity Theory Siegel Weil Formula Sw Loc Fin Dual A gram R mem  7aefb35ac2b8
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Sw Loc Fin Dual A gram R mem  7aefb35ac2b8 construction uses the P2 M Positivity Theory Siegel Weil Formula Sw Loc Fin Dual A gram R mem  7aefb35ac2b8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalCharacterIntegrals/AnnihilatorDuality.lean#L97-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalCharacterIntegrals/AnnihilatorDuality.lean#L97-L105

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Definitions.hex_a9.hex_c8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_AnnihilatorDuality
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

theorem P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_gramR_mem__7aefb35ac2b8 (R : Type) [CommRing R] [Algebra F R] (σ : E →ₐ[F] E) (hσ : ∀ x, σ (σ x) = x) {M n : ℕ}
    (J : Matrix (Fin M) (Fin M) E) (hJ : ∀ i j, σ (J j i) = J i j)
    (X : Fin n → Fin M → R ⊗[F] E) : gramR R σ J X ∈ HermR R σ n := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«SwLocFin».«DualA».«gramR_mem'» := P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_gramR_mem__7aefb35ac2b8
