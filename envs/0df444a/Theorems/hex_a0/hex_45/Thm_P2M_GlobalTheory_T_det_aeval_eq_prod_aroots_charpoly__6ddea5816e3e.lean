-- Prove2me | Theorems.hex_a0.hex_45.Thm_P2M_GlobalTheory_T_det_aeval_eq_prod_aroots_charpoly__6ddea5816e3e
-- name    : P2M_GlobalTheory_T_det_aeval_eq_prod_aroots_charpoly__6ddea5816e3e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:40:58.594474+00:00
-- url     : https://prove2.me/theorems/a0453409-7850-5d4f-906a-5a92eca50539
-- title:
--   P2 M Global Theory T det aeval eq prod aroots charpoly  6ddea5816e3e: P2 M Global Theory T det aeval eq prod aroots charpoly  6ddea5816e3e
-- statement:
--   The P2 M Global Theory T det aeval eq prod aroots charpoly  6ddea5816e3e construction uses the P2 M Global Theory T det aeval eq prod aroots charpoly  6ddea5816e3e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetAevalEqProdArootsCharpolyStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetAevalEqProdArootsCharpolyStatement.lean#L10-L11

import Mathlib
import Definitions.hex_d6.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetAevalEqProdArootsCharpoly
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_ac.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetAevalEqProdArootsCharpolyStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_93.hex_95.Thm_GlobalTheory_QBox_SV_prod
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_ac.hex_b8.Thm_GlobalTheory_UT_PhiOrder_Rep_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_a9.hex_54.Thm_ReciprocityTheory_PGsh_Up_MulStable_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_det_aeval_eq_prod_aroots_charpoly__6ddea5816e3e : ∀ (k Ω V : Type) [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] [AddCommGroup V] [Module k V] [Module.Finite k V] (φ : V →ₗ[k] V) (F : Polynomial k), algebraMap k Ω (LinearMap.det (Polynomial.aeval φ F)) = ((φ.charpoly.aroots Ω).map (fun a => Polynomial.aeval a F)).prod := by sorry

alias «GlobalTheory».«T».«det_aeval_eq_prod_aroots_charpoly'» := P2M_GlobalTheory_T_det_aeval_eq_prod_aroots_charpoly__6ddea5816e3e
