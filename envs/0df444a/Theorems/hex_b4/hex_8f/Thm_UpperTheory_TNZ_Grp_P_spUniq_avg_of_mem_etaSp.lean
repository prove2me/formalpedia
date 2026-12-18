-- Prove2me | Theorems.hex_b4.hex_8f.Thm_UpperTheory_TNZ_Grp_P_spUniq_avg_of_mem_etaSp
-- name    : UpperTheory.TNZ.Grp.P_spUniq.avg_of_mem_etaSp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T10:58:03.915503+00:00
-- url     : https://prove2.me/theorems/b48f3c8f-163e-58bc-8d20-47ea44440000
-- title:
--   P sp Uniq: avg of mem eta Sp
-- statement:
--   The P sp Uniq construction uses the avg of mem eta Sp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpUniq.lean#L111-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpUniq.lean#L111-L116

import Definitions.hex_5d.hex_05.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroBasicTwistOfSpecialForm
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_8a.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpUniq
import Theorems.hex_1c.hex_4a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_avg
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_a3.hex_31.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_OSAux_avg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open UpperTheory.TNZ.Grp.P_spUniq
variable {n : ℕ} (G : Grp k n)
variable {W : Type} [AddCommGroup W] [Module ℂ W]
variable (U : Subgroup (KG G)) [Fintype (KG G ⧸ U)]

theorem UpperTheory.TNZ.Grp.P_spUniq.avg_of_mem_etaSp (ρ : Representation ℂ (LG G) W) {w : W} (hw : w ∈ G.etaSp ρ) :
    avg G U ρ w = (Fintype.card (KG G ⧸ U) : ℂ) • w := by sorry
