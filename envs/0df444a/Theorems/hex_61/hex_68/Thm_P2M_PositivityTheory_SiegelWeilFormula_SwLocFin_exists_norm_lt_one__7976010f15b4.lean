-- Prove2me | Theorems.hex_61.hex_68.Thm_P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_exists_norm_lt_one__7976010f15b4
-- name    : P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_exists_norm_lt_one__7976010f15b4
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:53:15.00765+00:00
-- url     : https://prove2.me/theorems/6168811d-62e8-5d27-ae54-731599112f49
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Sw Loc Fin exists norm lt one  7976010f15b4: P2 M Positivity Theory Siegel Weil Formula Sw Loc Fin exists norm lt one  7976010f15b4
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Sw Loc Fin exists norm lt one  7976010f15b4 construction uses the P2 M Positivity Theory Siegel Weil Formula Sw Loc Fin exists norm lt one  7976010f15b4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/NontrivialLocalCharacter/ExistsPsiVNeOne.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/NontrivialLocalCharacter/ExistsPsiVNeOne.lean#L13-L15

import Definitions.hex_52.hex_71.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellP
import Definitions.hex_54.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_HermitianForms_AdelicCharacterLocalNontrivial
import Definitions.hex_92.hex_14.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_NontrivialLocalCharacter_ExistsPsiVNeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (v : HeightOneSpectrum (𝓞 F))

theorem P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_exists_norm_lt_one__7976010f15b4 : ∃ ϖ : Fv F v, 0 < ‖ϖ‖ ∧ ‖ϖ‖ < 1 := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«SwLocFin».«exists_norm_lt_one'» := P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_exists_norm_lt_one__7976010f15b4
