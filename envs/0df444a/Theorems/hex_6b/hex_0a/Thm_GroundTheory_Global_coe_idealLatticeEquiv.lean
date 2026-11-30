-- Prove2me | Theorems.hex_6b.hex_0a.Thm_GroundTheory_Global_coe_idealLatticeEquiv
-- name    : GroundTheory.Global.coe_idealLatticeEquiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:52:33.902072+00:00
-- url     : https://prove2.me/theorems/6b0aabf6-86b2-5dfb-b63c-1f6f1c9f11fc
-- title:
--   Global: coe ideal Lattice Equiv
-- statement:
--   The Global construction uses the coe ideal Lattice Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelePoisson.lean#L99-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelePoisson.lean#L99-L102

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

theorem GroundTheory.Global.coe_idealLatticeEquiv (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (y : ((J : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K)) :
    ((idealLatticeEquiv J y : idealLattice K J) : mixedSpace K) = mixedEmbedding K (y : K) := by sorry
