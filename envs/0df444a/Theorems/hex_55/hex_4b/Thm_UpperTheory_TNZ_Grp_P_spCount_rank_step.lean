-- Prove2me | Theorems.hex_55.hex_4b.Thm_UpperTheory_TNZ_Grp_P_spCount_rank_step
-- name    : UpperTheory.TNZ.Grp.P_spCount.rank_step
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T11:42:46.150211+00:00
-- url     : https://prove2.me/theorems/554bb662-2674-5a3e-97d3-f7953b79a7af
-- title:
--   P sp Count: rank step
-- statement:
--   The P sp Count construction uses the rank step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpCount.lean#L46-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpCount.lean#L46-L84

import Definitions.hex_5d.hex_05.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroBasicTwistOfSpecialForm
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_a5.hex_29.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpCount
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp UpperTheory.TNZ.Grp.P_spCount
variable {M W : Type} [Group M] [AddCommGroup W] [Module ℂ W]

theorem UpperTheory.TNZ.Grp.P_spCount.rank_step {ρ : Representation ℂ M W} (H : Subgroup M) (η : M → ℂ) (S T : Subrepresentation ρ)
    (_hTS : T ≤ S) :
    Module.rank ℂ ↥(eS H η ρ ⊓ S.toSubmodule) ≤
      Module.rank ℂ ↥(eS H η ρ ⊓ T.toSubmodule) + Module.rank ℂ ↥(eS H η (subQuot S T)) := by sorry
