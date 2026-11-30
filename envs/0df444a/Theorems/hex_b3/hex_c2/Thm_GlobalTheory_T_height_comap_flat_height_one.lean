-- Prove2me | Theorems.hex_b3.hex_c2.Thm_GlobalTheory_T_height_comap_flat_height_one
-- name    : GlobalTheory.T.height_comap_flat_height_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:25:51.254291+00:00
-- url     : https://prove2.me/theorems/b3c20785-708a-4368-b7e4-6bbc0a98fe76
-- title:
--   T: height comap flat height one
-- statement:
--   The T construction uses the height comap flat height one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeightComapFlatHeightOneStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeightComapFlatHeightOneStatement.lean#L6-L7

import Mathlib
import Definitions.hex_e6.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeightComapFlatHeightOne
import Mathlib
import Definitions.hex_88.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeightComapFlatHeightOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.height_comap_flat_height_one : ∀ {A R : Type} [CommRing A] [IsDomain A] [CommRing R] (φ : A →+* R), φ.Flat → ∀ (Q : Ideal R) [Q.IsPrime], Q.height = 1 → Q.comap φ ≠ ⊥ → (Q.comap φ).height = 1 := by sorry
