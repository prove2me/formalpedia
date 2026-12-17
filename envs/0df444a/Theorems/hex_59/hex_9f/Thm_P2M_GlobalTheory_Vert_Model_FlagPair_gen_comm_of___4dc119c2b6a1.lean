-- Prove2me | Theorems.hex_59.hex_9f.Thm_P2M_GlobalTheory_Vert_Model_FlagPair_gen_comm_of___4dc119c2b6a1
-- name    : P2M_GlobalTheory_Vert_Model_FlagPair_gen_comm_of___4dc119c2b6a1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:32:46.231579+00:00
-- url     : https://prove2.me/theorems/599f4cf2-8763-5e5d-973b-1fc82c889319
-- title:
--   P2 M Global Theory Vert Model Flag Pair gen comm of   4dc119c2b6a1: P2 M Global Theory Vert Model Flag Pair gen comm of   4dc119c2b6a1
-- statement:
--   The P2 M Global Theory Vert Model Flag Pair gen comm of   4dc119c2b6a1 construction uses the P2 M Global Theory Vert Model Flag Pair gen comm of   4dc119c2b6a1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPairTwoStepExchange.lean#L183-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPairTwoStepExchange.lean#L183-L188

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_47.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Adj
import Definitions.hex_46.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairPullback
import Definitions.hex_f9.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairTwoStepExchange
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory.VB (IsVB IsSubbundle)
open GlobalTheory.CechPic
open GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.Model GlobalTheory.Vert.Model.FlagPair
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {Z : Model O}
  {E E' : Z.X.Modules} {φ : Z.GenIso E E'} {r : ℕ}

theorem P2M_GlobalTheory_Vert_Model_FlagPair_gen_comm_of___4dc119c2b6a1 (P P' : FlagPair φ r) (i : Fin (r + 1)) (e : P.fl.F i ⟶ P'.fl.F i)
    (he : e ≫ P'.fl.ι i = P.fl.ι i) (e' : P.fl'.F i ⟶ P'.fl'.F i)
    (he' : e' ≫ P'.fl'.ι i = P.fl'.ι i) :
    (P.gen i).hom ≫ Z.genRes.map e' = Z.genRes.map e ≫ (P'.gen i).hom := by sorry

alias «GlobalTheory».«Vert».«Model».«FlagPair».«gen_comm_of_ι» := P2M_GlobalTheory_Vert_Model_FlagPair_gen_comm_of___4dc119c2b6a1
