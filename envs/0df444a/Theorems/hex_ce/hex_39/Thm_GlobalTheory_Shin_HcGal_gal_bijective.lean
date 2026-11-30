-- Prove2me | Theorems.hex_ce.hex_39.Thm_GlobalTheory_Shin_HcGal_gal_bijective
-- name    : GlobalTheory.Shin.HcGal.gal_bijective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:11:03.802952+00:00
-- url     : https://prove2.me/theorems/ce39cad6-eed2-4841-85f8-83b02e69f55d
-- title:
--   Hc Gal: gal bijective
-- statement:
--   The Hc Gal construction uses the gal bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInductionGLFieldAutomorphism.lean#L60-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInductionGLFieldAutomorphism.lean#L60-L63

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_be.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLFieldAutomorphism
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.HcGal
variable {F F' : Type} [Field F] [Field F']

theorem GlobalTheory.Shin.HcGal.gal_bijective (t : F ≃+* F') (n : ℕ) : Function.Bijective (gal (t : F →+* F') n) := by sorry
