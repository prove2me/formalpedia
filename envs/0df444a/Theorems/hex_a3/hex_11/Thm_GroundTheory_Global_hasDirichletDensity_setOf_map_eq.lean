-- Prove2me | Theorems.hex_a3.hex_11.Thm_GroundTheory_Global_hasDirichletDensity_setOf_map_eq
-- name    : GroundTheory.Global.hasDirichletDensity_setOf_map_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:29:55.154522+00:00
-- url     : https://prove2.me/theorems/a311e208-13d2-5300-9abd-2dc2b132c8f6
-- title:
--   Global: has Dirichlet Density set Of map eq
-- statement:
--   The Global construction uses the has Dirichlet Density set Of map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/RayClassDensity.lean#L312-L331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/RayClassDensity.lean#L312-L331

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

theorem GroundTheory.Global.hasDirichletDensity_setOf_map_eq (hqs : Function.Surjective q) (c : G) :
    {v : HeightOneSpectrum (𝓞 K) | ∀ π : (v.adicCompletion K)ˣ,
      Valued.v (π : v.adicCompletion K) = WithZero.exp (-1 : ℤ) →
        q (finiteEmbedding v π) = c}.HasDirichletDensity (1 / Nat.card G) := by sorry
