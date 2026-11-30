-- Prove2me | Theorems.hex_b4.hex_32.Thm_P2M_GlobalTheory_LBObs_FrameCoc_res_res__eac5f482aa2e
-- name    : P2M_GlobalTheory_LBObs_FrameCoc_res_res__eac5f482aa2e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:31:19.305772+00:00
-- url     : https://prove2.me/theorems/b432c6ec-9f4a-5851-abfb-e3f79a61b74a
-- title:
--   P2 M Global Theory LBObs Frame Coc res res  eac5f482aa2e: P2 M Global Theory LBObs Frame Coc res res  eac5f482aa2e
-- statement:
--   The P2 M Global Theory LBObs Frame Coc res res  eac5f482aa2e construction uses the P2 M Global Theory LBObs Frame Coc res res  eac5f482aa2e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsMultiplicativeOneCocycleOpensOfIsLineBundleFra.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsMultiplicativeOneCocycleOpensOfIsLineBundleFra.lean#L9-L14

import Definitions.hex_e5.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasOpens
import Definitions.hex_88.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMultiplicativeOneCocycleOpensOfIsLineBundleFra
import Theorems.hex_ea.hex_7e.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_res_res__b0a8af1c3378
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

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
open GlobalTheory GlobalTheory.LBObs GlobalTheory.LBObs.FrameCoc

theorem P2M_GlobalTheory_LBObs_FrameCoc_res_res__eac5f482aa2e {X : Scheme.{0}} {U V W : X.Opens} (h : W ≤ V) (h' : V ≤ U) (x : Γ(X, U)ˣ) :
    res h (res h' x) = res (h.trans h') x := by sorry

alias «GlobalTheory».«LBObs».«FrameCoc».«res_res'» := P2M_GlobalTheory_LBObs_FrameCoc_res_res__eac5f482aa2e
