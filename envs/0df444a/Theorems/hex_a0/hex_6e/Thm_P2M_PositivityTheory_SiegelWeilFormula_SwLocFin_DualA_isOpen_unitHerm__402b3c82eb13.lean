-- Prove2me | Theorems.hex_a0.hex_6e.Thm_P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_isOpen_unitHerm__402b3c82eb13
-- name    : P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_isOpen_unitHerm__402b3c82eb13
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:16:38.216901+00:00
-- url     : https://prove2.me/theorems/a06e7c46-c510-54b7-85dd-94852176f3ec
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Sw Loc Fin Dual A is Open unit Herm  402b3c82eb13: P2 M Positivity Theory Siegel Weil Formula Sw Loc Fin Dual A is Open unit Herm  402b3c82eb13
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Sw Loc Fin Dual A is Open unit Herm  402b3c82eb13 construction uses the P2 M Positivity Theory Siegel Weil Formula Sw Loc Fin Dual A is Open unit Herm  402b3c82eb13 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalCharacterIntegrals/AnnihilatorDuality.lean#L306-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalCharacterIntegrals/AnnihilatorDuality.lean#L306-L312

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
variable {v : HeightOneSpectrum (𝓞 F)}
variable (v)
variable {v}

theorem P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_isOpen_unitHerm__402b3c82eb13 (σ : E →ₐ[F] E) (n : ℕ) :
    IsOpen {S : HermR (Fv F v) σ n | IsUnit (S : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)).det} := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«SwLocFin».«DualA».«isOpen_unitHerm'» := P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_isOpen_unitHerm__402b3c82eb13
