-- Prove2me | Theorems.hex_95.hex_91.Thm_GlobalTheory_T_hInv_of_directed_union_subalgebras
-- name    : GlobalTheory.T.hInv_of_directed_union_subalgebras
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:05:24.170484+00:00
-- url     : https://prove2.me/theorems/9591cdc7-f495-5827-8084-dd5b85e4e8fe
-- title:
--   T: h Inv of directed union subalgebras
-- statement:
--   The T construction uses the h Inv of directed union subalgebras property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HInvOfDirectedUnionStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HInvOfDirectedUnionStatement.lean#L9-L10

import Mathlib
import Definitions.hex_b0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HInvOfDirectedUnion
import Mathlib
import Definitions.hex_30.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HInv
import Definitions.hex_95.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimLtTopOfEssFiniteType
import Definitions.hex_b6.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HInvOfDirectedUnionStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hInv_of_directed_union_subalgebras : ∀ (q : ℕ) [NeZero q] (A : Type) [CommRing A] (ι : Type) [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι] (S : ι → Subalgebra ℤ A), Monotone S → (∀ a, ∃ i, a ∈ S i) → (∀ i, IsUnit (q : S i)) → (∀ i, HInv q (S i)) → HInv q A := by sorry
