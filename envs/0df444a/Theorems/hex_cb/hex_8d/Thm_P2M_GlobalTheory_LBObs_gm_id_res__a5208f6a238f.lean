-- Prove2me | Theorems.hex_cb.hex_8d.Thm_P2M_GlobalTheory_LBObs_gm_id_res__a5208f6a238f
-- name    : P2M_GlobalTheory_LBObs_gm_id_res__a5208f6a238f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:31:40.909747+00:00
-- url     : https://prove2.me/theorems/cb8de4d0-6716-52aa-a2e8-b06da610276f
-- title:
--   P2 M Global Theory LBObs gm id res  a5208f6a238f: P2 M Global Theory LBObs gm id res  a5208f6a238f
-- statement:
--   The P2 M Global Theory LBObs gm id res  a5208f6a238f construction uses the P2 M Global Theory LBObs gm id res  a5208f6a238f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LbIsoOfIsFrame.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LbIsoOfIsFrame.lean#L14-L16

import Mathlib
import Definitions.hex_e5.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasOpens
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_76.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LbIsoOfIsFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs GlobalTheory.LBObs GlobalTheory.AbLaw GlobalTheory.AbDual GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LBObs

theorem P2M_GlobalTheory_LBObs_gm_id_res__a5208f6a238f {X : Scheme.{0}} {U V : X.Opens} (hle : V ≤ U) {x : X} (hx : x ∈ V) (a : Γ(X, U)ˣ) :
    gm (𝟙 X) x V (ReciprocityTheory.ChartRestriction.G.Semi.res hle a) = gm (𝟙 X) x U a := by sorry

alias «GlobalTheory».«LBObs».«gm_id_res'» := P2M_GlobalTheory_LBObs_gm_id_res__a5208f6a238f
