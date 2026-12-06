-- Prove2me | Theorems.hex_ce.hex_07.Thm_P2M_GlobalTheory_Vert_Model_FlagPair___grIso_hom_594bc3dcfcba
-- name    : P2M_GlobalTheory_Vert_Model_FlagPair___grIso_hom_594bc3dcfcba
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T00:48:10.436634+00:00
-- url     : https://prove2.me/theorems/ce078ccf-3ba0-59d8-abbf-8079ee2124bf
-- title:
--   P2 M Global Theory Vert Model Flag Pair   gr Iso hom 594bc3dcfcba: P2 M Global Theory Vert Model Flag Pair   gr Iso hom 594bc3dcfcba
-- statement:
--   The P2 M Global Theory Vert Model Flag Pair   gr Iso hom 594bc3dcfcba construction uses the P2 M Global Theory Vert Model Flag Pair   gr Iso hom 594bc3dcfcba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsIsoGenResMapSmulHom.lean#L527-L529
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsIsoGenResMapSmulHom.lean#L527-L529

import Mathlib
import Definitions.hex_64.hex_f0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsEffAddNsmulDiv
import Definitions.hex_ba.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsVBAndClsDetOfShortExact
import Definitions.hex_11.hex_59.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAffineHomFromSpecResidueField
import Definitions.hex_4a.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoGenResMapSmulHom
import Theorems.hex_08.hex_2c.Thm_GlobalTheory_AbLaw_Segre_val_res
import Theorems.hex_7a.hex_81.Thm_GlobalTheory_Cartier_ext_germK
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_6f.hex_9a.Thm_GlobalTheory_Cartier_val_res
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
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

theorem P2M_GlobalTheory_Vert_Model_FlagPair___grIso_hom_594bc3dcfcba (i : Fin N) : Z.genRes.map (P.fl.π i) ≫ (P.grIso i).hom =
    (P.gen i.succ).hom ≫ Z.genRes.map (P.fl'.π i) := by sorry

alias «GlobalTheory».«Vert».«Model».«FlagPair».«π_grIso_hom» := P2M_GlobalTheory_Vert_Model_FlagPair___grIso_hom_594bc3dcfcba
