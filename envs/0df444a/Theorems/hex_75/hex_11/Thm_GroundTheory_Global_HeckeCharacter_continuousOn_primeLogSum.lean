-- Prove2me | Theorems.hex_75.hex_11.Thm_GroundTheory_Global_HeckeCharacter_continuousOn_primeLogSum
-- name    : GroundTheory.Global.HeckeCharacter.continuousOn_primeLogSum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:09:34.10417+00:00
-- url     : https://prove2.me/theorems/7511c6fb-eaaf-5062-8009-6537931c36a0
-- title:
--   Hecke Character: continuous On prime Log Sum
-- statement:
--   The Hecke Character construction uses the continuous On prime Log Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/PrimeSumBounded.lean#L74-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/PrimeSumBounded.lean#L74-L115

import Mathlib
import Definitions.hex_72.hex_2f.Def_GroundTheory_GlobalFields_TateThesis_Nonvanishing
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Definitions.hex_5f.hex_dc.Def_GroundTheory_GlobalFields_TateThesis_PrimeSumBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Complex Topology Filter Set
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)

theorem GroundTheory.Global.HeckeCharacter.continuousOn_primeLogSum : ContinuousOn χ.primeLogSum (Ioi 1) := by sorry
