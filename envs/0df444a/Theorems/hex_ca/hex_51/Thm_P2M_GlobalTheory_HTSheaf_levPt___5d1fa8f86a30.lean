-- Prove2me | Theorems.hex_ca.hex_51.Thm_P2M_GlobalTheory_HTSheaf_levPt___5d1fa8f86a30
-- name    : P2M_GlobalTheory_HTSheaf_levPt___5d1fa8f86a30
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:06:54.469867+00:00
-- url     : https://prove2.me/theorems/ca513108-5e5e-5cfd-b053-338d46bee8e0
-- title:
--   P2 M Global Theory HTSheaf lev Pt   5d1fa8f86a30: P2 M Global Theory HTSheaf lev Pt   5d1fa8f86a30
-- statement:
--   The P2 M Global Theory HTSheaf lev Pt   5d1fa8f86a30 construction uses the P2 M Global Theory HTSheaf lev Pt   5d1fa8f86a30 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FibLatPreSubSpanSubLe.lean#L263-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FibLatPreSubSpanSubLe.lean#L263-L264

import Mathlib
import Definitions.hex_81.hex_49.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SplitMapEqZeroOfMemAnn
import Definitions.hex_45.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FibLatPreSubSpanSubLe
import Theorems.hex_e1.hex_ea.Thm_GlobalTheory_ComplexPoints_top_le_preimage_iff
import Theorems.hex_a9.hex_6d.Thm_GlobalTheory_PtNorm_isLocalRing_intO
import Theorems.hex_71.hex_77.Thm_GlobalTheory_PtNorm_top_le_preimage_iff
import Theorems.hex_6c.hex_76.Thm_GlobalTheory_TangentOrigin_top_le_preimage_iff
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace NumberField MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct NNReal CategoryTheory.Obj CategoryTheory.MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.HTLat GlobalTheory.LocM GlobalTheory.ChTor
open GlobalTheory.PtNorm (evz top_le_preimage_iff isLocalRing_intO)
open Formalism.MainNotions.DIV.Cons (SCF intO)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HTSheaf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {p : ℕ} {C : SCF p}
  (P : PointsOfFlagModel.PtC Y C)

theorem P2M_GlobalTheory_HTSheaf_levPt___5d1fa8f86a30 (k : ℕ) (a : Dw.La) : (levPt P k a).left ≫ abVarι P = P.y ≫ (Y.oF.etaA a ^ (l.A / k)).left := by sorry

alias «GlobalTheory».«HTSheaf».«levPt_ι» := P2M_GlobalTheory_HTSheaf_levPt___5d1fa8f86a30
