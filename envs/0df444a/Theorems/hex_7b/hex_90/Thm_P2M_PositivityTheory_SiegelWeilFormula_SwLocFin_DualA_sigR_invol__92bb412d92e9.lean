-- Prove2me | Theorems.hex_7b.hex_90.Thm_P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_sigR_invol__92bb412d92e9
-- name    : P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_sigR_invol__92bb412d92e9
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T22:48:44.216926+00:00
-- url     : https://prove2.me/theorems/7b90c8d0-193c-5b42-8d96-9c74567ec29f
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Sw Loc Fin Dual A sig R invol  92bb412d92e9: P2 M Positivity Theory Siegel Weil Formula Sw Loc Fin Dual A sig R invol  92bb412d92e9
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Sw Loc Fin Dual A sig R invol  92bb412d92e9 construction uses the P2 M Positivity Theory Siegel Weil Formula Sw Loc Fin Dual A sig R invol  92bb412d92e9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalCharacterIntegrals/AnnihilatorDuality.lean#L90-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalCharacterIntegrals/AnnihilatorDuality.lean#L90-L95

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

theorem P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_sigR_invol__92bb412d92e9 (R : Type) [CommRing R] [Algebra F R] (σ : E →ₐ[F] E) (hσ : ∀ x, σ (σ x) = x)
    (x : R ⊗[F] E) : sigR R σ (sigR R σ x) = x := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«SwLocFin».«DualA».«sigR_invol'» := P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_sigR_invol__92bb412d92e9
