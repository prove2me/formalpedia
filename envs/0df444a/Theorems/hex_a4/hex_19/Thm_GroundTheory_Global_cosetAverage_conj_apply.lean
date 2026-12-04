-- Prove2me | Theorems.hex_a4.hex_19.Thm_GroundTheory_Global_cosetAverage_conj_apply
-- name    : GroundTheory.Global.cosetAverage_conj_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:59:47.508216+00:00
-- url     : https://prove2.me/theorems/a4199f32-455b-54f7-9c32-11f15179c2a0
-- title:
--   Global: coset Average conj apply
-- statement:
--   The Global construction uses the coset Average conj apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/Series.lean#L44-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/Series.lean#L44-L47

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

theorem GroundTheory.Global.cosetAverage_conj_apply (I : Subgroup G) [Finite I] (f : G → ℂ) (g : G) :
    cosetAverage I (fun x => conj (f x)) g = conj (cosetAverage I f g) := by sorry
