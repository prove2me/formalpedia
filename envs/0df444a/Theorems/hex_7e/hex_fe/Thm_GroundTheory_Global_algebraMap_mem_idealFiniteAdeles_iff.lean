-- Prove2me | Theorems.hex_7e.hex_fe.Thm_GroundTheory_Global_algebraMap_mem_idealFiniteAdeles_iff
-- name    : GroundTheory.Global.algebraMap_mem_idealFiniteAdeles_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:00:32.020093+00:00
-- url     : https://prove2.me/theorems/7efe9949-9150-59f6-b491-5953323e4108
-- title:
--   Global: algebra Map mem ideal Finite Adeles iff
-- statement:
--   The Global construction uses the algebra Map mem ideal Finite Adeles iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelePoisson.lean#L51-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelePoisson.lean#L51-L56

import Mathlib
import Definitions.hex_aa.hex_98.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhat
import Definitions.hex_25.hex_3f.Def_GroundTheory_GlobalFields_TateThesis_TraceLatticePoisson
import Definitions.hex_04.hex_2c.Def_GroundTheory_GlobalFields_IdeleGroups_ClassGroup
import Definitions.hex_99.hex_0f.Def_GroundTheory_GlobalFields_TateThesis_AdelePoisson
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
open NumberField NumberField.mixedEmbedding IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  MeasureTheory Measure Filter WithZero
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap FourierTransform Real Classical
  nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Global.algebraMap_mem_idealFiniteAdeles_iff (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (k : K) :
    algebraMap K 𝔸ᶠ[K] k ∈ idealFiniteAdeles I ↔ k ∈ (I : FractionalIdeal (𝓞 K)⁰ K) := by sorry
