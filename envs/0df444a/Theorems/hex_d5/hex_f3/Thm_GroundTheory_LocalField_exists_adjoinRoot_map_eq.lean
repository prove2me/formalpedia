-- Prove2me | Theorems.hex_d5.hex_f3.Thm_GroundTheory_LocalField_exists_adjoinRoot_map_eq
-- name    : GroundTheory.LocalField.exists_adjoinRoot_map_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:02:00.288327+00:00
-- url     : https://prove2.me/theorems/d5f38edf-43b7-5855-a1cc-7149705845df
-- title:
--   Local Field: exists adjoin Root map eq
-- statement:
--   The Local Field construction uses the exists adjoin Root map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateReciprocity/Descent.lean#L304-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateReciprocity/Descent.lean#L304-L314

import Mathlib
import Definitions.hex_ff.hex_35.Def_GroundTheory_LocalFields_LubinTateReciprocity_TwistedPoint
import Definitions.hex_82.hex_ae.Def_GroundTheory_LocalFields_CompletedUnramified
import Definitions.hex_94.hex_bb.Def_GroundTheory_LocalFields_LubinTateTower
import Definitions.hex_40.hex_6f.Def_GroundTheory_LocalFields_UnramifiedExistence
import Definitions.hex_96.hex_ae.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_DescentPowerSubgroups
import Definitions.hex_3b.hex_bf.Def_GroundTheory_LocalFields_LubinTateReciprocity_Descent
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries IsLocalRing ValuativeRel GroundTheory.LocalField.FormalGroup
open scoped Topology
open GroundTheory GroundTheory.LocalField
variable {R : Type*} [CommRing R]

theorem GroundTheory.LocalField.exists_adjoinRoot_map_eq {S : Type*} [CommRing S] (ι : R →+* S) (p : Polynomial R)
    {q : Polynomial S} (hq : q ∣ p.map ι) (hqm : q.Monic) (z : AdjoinRoot q)
    (d : Fin (AdjoinRoot.powerBasis' hqm).dim → R)
    (hd : ∀ i, ι (d i) = (AdjoinRoot.powerBasis' hqm).basis.repr z i) :
    ∃ y : AdjoinRoot p, AdjoinRoot.map ι p q hq y = z := by sorry
