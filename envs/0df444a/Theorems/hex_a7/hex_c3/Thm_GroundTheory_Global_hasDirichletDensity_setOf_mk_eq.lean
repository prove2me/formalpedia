-- Prove2me | Theorems.hex_a7.hex_c3.Thm_GroundTheory_Global_hasDirichletDensity_setOf_mk_eq
-- name    : GroundTheory.Global.hasDirichletDensity_setOf_mk_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:52:34.089358+00:00
-- url     : https://prove2.me/theorems/a7c3537d-9a6f-56cd-9d16-da22d82fc1eb
-- title:
--   Global: has Dirichlet Density set Of mk eq
-- statement:
--   The Global construction uses the has Dirichlet Density set Of mk eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/RayClassDensity.lean#L335-L353
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/RayClassDensity.lean#L335-L353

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

theorem GroundTheory.Global.hasDirichletDensity_setOf_mk_eq {H : Subgroup (IdeleGroup K)}
    (hH : IsOpen (H : Set (IdeleGroup K))) (hK : (IdeleGroup.diagonal K).range ≤ H) [H.FiniteIndex]
    (c : IdeleGroup K ⧸ H) :
    {v : HeightOneSpectrum (𝓞 K) | ∀ π : (v.adicCompletion K)ˣ,
      Valued.v (π : v.adicCompletion K) = WithZero.exp (-1 : ℤ) →
        ((finiteEmbedding v π : IdeleGroup K) : IdeleGroup K ⧸ H) = c}.HasDirichletDensity
      (1 / Nat.card (IdeleGroup K ⧸ H)) := by sorry
