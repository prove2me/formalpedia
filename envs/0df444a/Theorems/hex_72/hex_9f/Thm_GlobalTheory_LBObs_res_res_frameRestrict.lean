-- Prove2me | Theorems.hex_72.hex_9f.Thm_GlobalTheory_LBObs_res_res_frameRestrict
-- name    : GlobalTheory.LBObs.res_res_frameRestrict
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:12:18.964291+00:00
-- url     : https://prove2.me/theorems/729f6d75-16a0-5a3d-b2bd-4a6b14d88321
-- title:
--   LBObs: res res frame Restrict
-- statement:
--   The LBObs construction uses the res res frame Restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLineBundleFrameOnBasisRestrictFinerOpens.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLineBundleFrameOnBasisRestrictFinerOpens.lean#L11-L16

import Definitions.hex_e5.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasOpens
import Definitions.hex_dd.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineBundleFrameOnBasisRestrictFinerOpens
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
set_option autoImplicit false
open GlobalTheory GlobalTheory.LBObs

theorem GlobalTheory.LBObs.res_res_frameRestrict {X : Scheme.{0}} {U V W : X.Opens} (h : V ≤ U) (h' : W ≤ V) (x : Γ(X, U)ˣ) :
    res h' (res h x) = res (h'.trans h) x := by sorry
