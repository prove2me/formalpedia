-- Prove2me | Theorems.hex_5c.hex_6f.Thm_GroundTheory_Global_classChar_ne_one
-- name    : GroundTheory.Global.classChar_ne_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:40:07.794523+00:00
-- url     : https://prove2.me/theorems/5c6fd3bd-2e97-50cc-9b9a-a3baa7cdf1ee
-- title:
--   Global: class Char ne one
-- statement:
--   The Global construction uses the class Char ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/RayClassDensity.lean#L150-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/RayClassDensity.lean#L150-L159

import Mathlib
import Definitions.hex_5f.hex_dc.Def_GroundTheory_GlobalFields_TateThesis_PrimeSumBounded
import Definitions.hex_87.hex_5c.Def_GroundTheory_GlobalFields_TateThesis_HeckeCharRayClass
import Definitions.hex_72.hex_8b.Def_GroundTheory_GlobalFields_TateThesis_DegreeOneDensity
import Definitions.hex_8b.hex_33.Def_GroundTheory_GlobalFields_TateThesis_RayClassDensity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open GroundTheory GroundTheory.Global
open IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
variable {G : Type*} [CommGroup G] [Finite G] (q : IdeleGroup K →* G)
  (hq : IsOpen (q.ker : Set (IdeleGroup K))) (hK : (IdeleGroup.diagonal K).range ≤ q.ker)
include hq hK

theorem GroundTheory.Global.classChar_ne_one (hqs : Function.Surjective q) {φ : AddChar (Additive G) ℂ} (hφ : φ ≠ 0) :
    classChar q hq hK φ ≠ 1 := by sorry
