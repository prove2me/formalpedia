-- Prove2me | Theorems.hex_80.hex_81.Thm_GroundTheory_Global_HasDirichletDensity_union
-- name    : GroundTheory.Global.HasDirichletDensity.union
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:22:29.543595+00:00
-- url     : https://prove2.me/theorems/80815432-7d62-5b1f-b9c6-f62cb23b814d
-- title:
--   Has Dirichlet Density: union
-- statement:
--   The Has Dirichlet Density construction uses the union property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/Chebotarev.lean#L55-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/Chebotarev.lean#L55-L61

import Mathlib
import Definitions.hex_2d.hex_ed.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevCount
import Definitions.hex_ff.hex_3a.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevAbelian
import Definitions.hex_72.hex_8b.Def_GroundTheory_GlobalFields_TateThesis_DegreeOneDensity
import Definitions.hex_78.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_Chebotarev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IntermediateField AdeleBaseChange Filter Topology Set
noncomputable section
universe u
variable {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E]

theorem GroundTheory.Global.HasDirichletDensity.union {A B : Set (HeightOneSpectrum (𝓞 K))} {a b : ℝ}
    (hA : A.HasDirichletDensity a) (hB : B.HasDirichletDensity b) (hd : Disjoint A B) :
    (A ∪ B).HasDirichletDensity (a + b) := by sorry
