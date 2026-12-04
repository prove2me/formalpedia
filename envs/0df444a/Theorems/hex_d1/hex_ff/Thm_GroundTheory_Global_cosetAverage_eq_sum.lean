-- Prove2me | Theorems.hex_d1.hex_ff.Thm_GroundTheory_Global_cosetAverage_eq_sum
-- name    : GroundTheory.Global.cosetAverage_eq_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:45:42.518748+00:00
-- url     : https://prove2.me/theorems/d1ff7e80-9f9a-5c62-8095-4079ce20b44f
-- title:
--   Global: coset Average eq sum
-- statement:
--   The Global construction uses the coset Average eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/Series.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/Series.lean#L17-L19

import Mathlib
import Definitions.hex_6c.hex_cc.Def_GroundTheory_GlobalFields_Artin_MemInvariantsCompSubtypeIff
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Definitions.hex_f7.hex_cf.Def_GroundTheory_GlobalFields_Artin_Series
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open IsDedekindDomain NumberField Filter Topology ComplexConjugate
open GroundTheory GroundTheory.Global
variable {G : Type*} [Group G]

theorem GroundTheory.Global.cosetAverage_eq_sum (I : Subgroup G) [Fintype I] (f : G → ℂ) (g : G) :
    cosetAverage I f g = (Nat.card I : ℂ)⁻¹ * ∑ i : I, f (g * i) := by sorry
