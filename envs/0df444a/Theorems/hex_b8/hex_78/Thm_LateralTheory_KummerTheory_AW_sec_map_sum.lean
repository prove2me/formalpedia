-- Prove2me | Theorems.hex_b8.hex_78.Thm_LateralTheory_KummerTheory_AW_sec_map_sum
-- name    : LateralTheory.KummerTheory.AW.sec_map_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:17:32.725352+00:00
-- url     : https://prove2.me/theorems/b8786f28-90a4-50f7-b35f-5c7869bdb0eb
-- title:
--   AW: sec map sum
-- statement:
--   The AW construction uses the sec map sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/CupAWCutEv.lean#L59-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/CupAWCutEv.lean#L59-L61

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_26.hex_9f.Def_Development_EtaleCohomology_KummerTheory_CupAWCutEv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.AW
variable {R : Type} [CommRing R]
variable {E : Spc} {I : Cx R} {n : ℤ}

theorem LateralTheory.KummerTheory.AW.sec_map_sum {F G : Shv R} {ι : Type*} (s : Finset ι) (φ : ι → (F ⟶ G)) {U : Scheme.{0}} (x : Sec F U) :
    Sec.map (∑ i ∈ s, φ i) x = ∑ i ∈ s, Sec.map (φ i) x := by sorry
