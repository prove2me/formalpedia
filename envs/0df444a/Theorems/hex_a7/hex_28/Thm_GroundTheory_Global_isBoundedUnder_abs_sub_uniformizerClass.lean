-- Prove2me | Theorems.hex_a7.hex_28.Thm_GroundTheory_Global_isBoundedUnder_abs_sub_uniformizerClass
-- name    : GroundTheory.Global.isBoundedUnder_abs_sub_uniformizerClass
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:41:42.563104+00:00
-- url     : https://prove2.me/theorems/a7285245-9b49-5528-b4a5-0a34217c9dfb
-- title:
--   Global: is Bounded Under abs sub uniformizer Class
-- statement:
--   The Global construction uses the is Bounded Under abs sub uniformizer Class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/RayClassDensity.lean#L243-L310
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/RayClassDensity.lean#L243-L310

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

theorem GroundTheory.Global.isBoundedUnder_abs_sub_uniformizerClass (hqs : Function.Surjective q) (c : G) :
    IsBoundedUnder (· ≤ ·) (𝓝[>] 1) fun s ↦
      |({v | v ∉ ramifiedPrimes q hq hK ∧ uniformizerClass q v = c} : Set _).primeIdealZetaSum s -
        1 / Nat.card G * (univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s| := by sorry
