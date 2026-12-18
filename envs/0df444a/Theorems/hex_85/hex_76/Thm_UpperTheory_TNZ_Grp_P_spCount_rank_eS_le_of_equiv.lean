-- Prove2me | Theorems.hex_85.hex_76.Thm_UpperTheory_TNZ_Grp_P_spCount_rank_eS_le_of_equiv
-- name    : UpperTheory.TNZ.Grp.P_spCount.rank_eS_le_of_equiv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T11:54:10.382186+00:00
-- url     : https://prove2.me/theorems/857640f0-3525-58bd-9419-54c9f05ccaf2
-- title:
--   P sp Count: rank e S le of equiv
-- statement:
--   The P sp Count construction uses the rank e S le of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpCount.lean#L23-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpCount.lean#L23-L39

import Definitions.hex_5d.hex_05.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroBasicTwistOfSpecialForm
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_a5.hex_29.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpCount
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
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

theorem UpperTheory.TNZ.Grp.P_spCount.rank_eS_le_of_equiv {X : Type} [AddCommGroup X] [Module ℂ X] (H : Subgroup M) (η : M → ℂ)
    {ρ : Representation ℂ M W} {τ : Representation ℂ M X} (φ : ρ.Equiv τ) :
    Module.rank ℂ ↥(eS H η ρ) ≤ Module.rank ℂ ↥(eS H η τ) := by sorry
