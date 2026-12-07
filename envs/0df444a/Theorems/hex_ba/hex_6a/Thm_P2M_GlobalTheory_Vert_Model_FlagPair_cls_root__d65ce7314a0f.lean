-- Prove2me | Theorems.hex_ba.hex_6a.Thm_P2M_GlobalTheory_Vert_Model_FlagPair_cls_root__d65ce7314a0f
-- name    : P2M_GlobalTheory_Vert_Model_FlagPair_cls_root__d65ce7314a0f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:19:24.897674+00:00
-- url     : https://prove2.me/theorems/ba6a0f75-a909-5001-b766-081ea0e46e14
-- title:
--   P2 M Global Theory Vert Model Flag Pair cls root  d65ce7314a0f: P2 M Global Theory Vert Model Flag Pair cls root  d65ce7314a0f
-- statement:
--   The P2 M Global Theory Vert Model Flag Pair cls root  d65ce7314a0f construction uses the P2 M Global Theory Vert Model Flag Pair cls root  d65ce7314a0f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsIsoGenResMapSmulHom.lean#L533-L536
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsIsoGenResMapSmulHom.lean#L533-L536

import Mathlib
import Definitions.hex_64.hex_f0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsEffAddNsmulDiv
import Definitions.hex_ba.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsVBAndClsDetOfShortExact
import Definitions.hex_11.hex_59.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAffineHomFromSpecResidueField
import Definitions.hex_4a.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoGenResMapSmulHom
import Theorems.hex_08.hex_2c.Thm_GlobalTheory_AbLaw_Segre_val_res
import Theorems.hex_7a.hex_81.Thm_GlobalTheory_Cartier_ext_germK
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_6f.hex_9a.Thm_GlobalTheory_Cartier_val_res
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
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory.LB (resG_resG resG_self val_res toMod coord ofSec)
open GlobalTheory.Cartier (IsRegularFn IsRegularSec SecMaps germ_resG ext_germK)
open GlobalTheory.VB (IsVB IsFrame IsSubbundle Chart det)
open GlobalTheory.Twist (resM resM_resM resM_smul app_resM)
open GlobalTheory GlobalTheory.Vert
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
open GlobalTheory.Vert.Model
variable {Z : Model O} {E E' : Z.X.Modules} {N : ℕ}
open GlobalTheory.Vert.Model.FlagPair
variable {φ : Z.GenIso E E'} (P : FlagPair φ N)

theorem P2M_GlobalTheory_Vert_Model_FlagPair_cls_root__d65ce7314a0f (i : Fin N) :
    cls _ (P.fl'.isLB_root i) = cls _ (P.fl.isLB_root i) - Z.vCls (P.div i).cls := by sorry

alias «GlobalTheory».«Vert».«Model».«FlagPair».«cls_root'» := P2M_GlobalTheory_Vert_Model_FlagPair_cls_root__d65ce7314a0f
