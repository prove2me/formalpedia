-- Prove2me | Theorems.hex_90.hex_40.Thm_UpperTheory_TNZ_Grp_P_DMul_minor_mul_sub_mem
-- name    : UpperTheory.TNZ.Grp.P_DMul.minor_mul_sub_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T10:21:13.001038+00:00
-- url     : https://prove2.me/theorems/90402c9d-907b-5660-b7aa-4f0ba214b198
-- title:
--   P DMul: minor mul sub mem
-- statement:
--   The P DMul construction uses the minor mul sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PDMul.lean#L11-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PDMul.lean#L11-L24

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_34.hex_6a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PDMul
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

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
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp UpperTheory.TNZ.Grp.P_DMul

theorem UpperTheory.TNZ.Grp.P_DMul.minor_mul_sub_mem {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → Prop) [DecidablePred p]
    (Q : Ideal R) (A B : Matrix ι ι R) (hB : ∀ i j, ¬ p i → p j → B i j ∈ Q) :
    ((A * B).submatrix (Subtype.val : {i // p i} → ι) Subtype.val).det -
      (A.submatrix (Subtype.val : {i // p i} → ι) Subtype.val).det *
        (B.submatrix (Subtype.val : {i // p i} → ι) Subtype.val).det ∈ Q := by sorry
