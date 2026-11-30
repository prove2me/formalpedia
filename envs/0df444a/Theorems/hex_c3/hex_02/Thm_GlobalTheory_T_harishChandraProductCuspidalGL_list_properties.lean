-- Prove2me | Theorems.hex_c3.hex_02.Thm_GlobalTheory_T_harishChandraProductCuspidalGL_list_properties
-- name    : GlobalTheory.T.harishChandraProductCuspidalGL_list_properties
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:14:13.794802+00:00
-- url     : https://prove2.me/theorems/c3024977-7fba-44bc-8d43-bb98837ce5c6
-- title:
--   T: harish Chandra Product Cuspidal GL list properties
-- statement:
--   The T construction uses the harish Chandra Product Cuspidal GL list properties property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraProductCuspidalGLListPropertiesStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraProductCuspidalGLListPropertiesStatement.lean#L7-L8

import Mathlib
import Definitions.hex_8c.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraProductCuspidalGLListProperties
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_3c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraProductCuspidalGLListPropertiesStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.harishChandraProductCuspidalGL_list_properties : ∀ (F : Type) [Field F] [Finite F] (θ : AlgebraicClosure F →* ℂ), (∀ L n, IsCl (J θ L n)) ∧ (∀ (L L' : List (ℕ × ℕ)) (n : ℕ), n = deg L + deg L' → J θ (L ++ L') n = hc (deg L) (deg L') (J θ L (deg L)) (J θ L' (deg L')) n) ∧ ∀ (L L' : List (ℕ × ℕ)) (n : ℕ), n = deg L → L.Perm L' → J θ L n = J θ L' n := by sorry
