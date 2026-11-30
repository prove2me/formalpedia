-- Prove2me | Theorems.hex_9d.hex_44.Thm_GlobalTheory_EtC_firstAndFinite_fg_over_first
-- name    : GlobalTheory.EtC.firstAndFinite_fg_over_first
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:44:10.73635+00:00
-- url     : https://prove2.me/theorems/9d4457fc-b59f-5dc2-a9e3-d52a4c09a7b7
-- title:
--   Et C: first And Finite fg over first
-- statement:
--   The Et C construction uses the first And Finite fg over first property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorPowerFirstFactorAdjoinFinsetFgOverFirst.lean#L8-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorPowerFirstFactorAdjoinFinsetFgOverFirst.lean#L8-L36

import Mathlib
import Definitions.hex_74.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstAndFinite
import Definitions.hex_29.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorPowerFirstFactorAdjoinFinsetFgOverFirst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open scoped TensorProduct
open GlobalTheory GlobalTheory.EtC

theorem GlobalTheory.EtC.firstAndFinite_fg_over_first : ∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (k : ℕ) (F : Finset A), ∃ F' : Finset (firstAndFinite R A k F), Algebra.adjoin R (Set.range (firstIncl R A k F) ∪ (F' : Set (firstAndFinite R A k F))) = ⊤ := by sorry
