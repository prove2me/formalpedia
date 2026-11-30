-- Prove2me | Theorems.hex_5b.hex_b4.Thm_LateralTheory_KummerTheory_TwSecPfGamma_mem_max_iff
-- name    : LateralTheory.KummerTheory.TwSecPfGamma.mem_max_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:22:41.377534+00:00
-- url     : https://prove2.me/theorems/5bb4dac2-2ca4-5d8d-8ea9-61349451721d
-- title:
--   Tw Sec Pf Gamma: mem max iff
-- statement:
--   The Tw Sec Pf Gamma construction uses the mem max iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/TwSecPfGamma.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/TwSecPfGamma.lean#L15-L18

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_48.hex_de.Def_Development_EtaleCohomology_KummerTheory_TwSecPfGamma
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC Polynomial
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.TwSecPfGamma

theorem LateralTheory.KummerTheory.TwSecPfGamma.mem_max_iff {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] (e : A ≃+* B) (x : B) :
    e.symm x ∈ IsLocalRing.maximalIdeal A ↔ x ∈ IsLocalRing.maximalIdeal B := by sorry
