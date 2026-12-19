-- Prove2me | Theorems.hex_b6.hex_6f.Thm_UpperTheory_TNZ_Grp_P_spCount_rank_le_of_filtration
-- name    : UpperTheory.TNZ.Grp.P_spCount.rank_le_of_filtration
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T11:40:01.741771+00:00
-- url     : https://prove2.me/theorems/b66f409e-bec6-5d17-a4f8-eab4ab29049a
-- title:
--   P sp Count: rank le of filtration
-- statement:
--   The P sp Count construction uses the rank le of filtration property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpCount.lean#L86-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpCount.lean#L86-L124

import Definitions.hex_5d.hex_05.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroBasicTwistOfSpecialForm
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_a5.hex_29.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpCount
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_74.hex_59.Thm_GlobalTheory_ChooseForms_Body_succ
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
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

theorem UpperTheory.TNZ.Grp.P_spCount.rank_le_of_filtration {ρ : Representation ℂ M W} (H : Subgroup M) (η : M → ℂ) {N : ℕ}
    (S : Fin (N + 1) → Subrepresentation ρ) (hmono : Monotone S) (h0 : S 0 = ⊥)
    (hN : S (Fin.last N) = ⊤) (r : Fin N → Cardinal)
    (hr : ∀ t : Fin N, Module.rank ℂ ↥(eS H η (subQuot (S t.succ) (S t.castSucc))) ≤ r t) :
    Module.rank ℂ ↥(eS H η ρ) ≤ ∑ t, r t := by sorry
