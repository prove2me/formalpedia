-- Prove2me | Theorems.hex_b0.hex_5d.Thm_P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_sigma_invol__d4d0ec3d6c2a
-- name    : P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_sigma_invol__d4d0ec3d6c2a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T22:54:21.566933+00:00
-- url     : https://prove2.me/theorems/b05d0186-eeac-58be-88e9-a3d68331a8a0
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Sw Loc Fin Dual A sigma invol  d4d0ec3d6c2a: P2 M Positivity Theory Siegel Weil Formula Sw Loc Fin Dual A sigma invol  d4d0ec3d6c2a
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Sw Loc Fin Dual A sigma invol  d4d0ec3d6c2a construction uses the P2 M Positivity Theory Siegel Weil Formula Sw Loc Fin Dual A sigma invol  d4d0ec3d6c2a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalCharacterIntegrals/AnnihilatorDuality.lean#L84-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalCharacterIntegrals/AnnihilatorDuality.lean#L84-L88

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

theorem P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_sigma_invol__d4d0ec3d6c2a (σ : E →ₐ[F] E) (hσ : ∀ (τ : E →+* ℂ) (x : E), τ (σ x) = star (τ x)) (x : E) :
    σ (σ x) = x := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«SwLocFin».«DualA».«sigma_invol'» := P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_sigma_invol__d4d0ec3d6c2a
