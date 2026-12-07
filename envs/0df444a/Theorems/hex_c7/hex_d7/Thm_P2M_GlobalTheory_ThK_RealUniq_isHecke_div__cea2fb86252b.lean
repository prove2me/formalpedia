-- Prove2me | Theorems.hex_c7.hex_d7.Thm_P2M_GlobalTheory_ThK_RealUniq_isHecke_div__cea2fb86252b
-- name    : P2M_GlobalTheory_ThK_RealUniq_isHecke_div__cea2fb86252b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:14:28.043712+00:00
-- url     : https://prove2.me/theorems/c7d7980f-bcf5-5588-b8af-aa723fd60104
-- title:
--   P2 M Global Theory Th K Real Uniq is Hecke div  cea2fb86252b: P2 M Global Theory Th K Real Uniq is Hecke div  cea2fb86252b
-- statement:
--   The P2 M Global Theory Th K Real Uniq is Hecke div  cea2fb86252b construction uses the P2 M Global Theory Th K Real Uniq is Hecke div  cea2fb86252b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRealmapsIsomorphism.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRealmapsIsomorphism.lean#L21-L23

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d6.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolActs
import Definitions.hex_f2.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDatumActionOfPairStatement
import Definitions.hex_21.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDataCountableRankStatement
import Definitions.hex_ac.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DixmierSchurOfRankLeAleph0Statement
import Definitions.hex_ba.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEquivHoweDualityRealPlacesStatement
import Definitions.hex_d1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealmapsIsomorphism
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.RealUniq
open GlobalTheory.RealActs
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_GlobalTheory_ThK_RealUniq_isHecke_div__cea2fb86252b {χ χ' : Chr F E} (h : GlobalTheory.LFun.IsHecke F E χ) (h' : GlobalTheory.LFun.IsHecke F E χ') :
    GlobalTheory.LFun.IsHecke F E (χ / χ') := by sorry

alias «GlobalTheory».«ThK».«RealUniq».«isHecke_div'» := P2M_GlobalTheory_ThK_RealUniq_isHecke_div__cea2fb86252b
