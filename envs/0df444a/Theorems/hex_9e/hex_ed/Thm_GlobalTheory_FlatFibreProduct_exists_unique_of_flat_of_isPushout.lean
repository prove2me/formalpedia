-- Prove2me | Theorems.hex_9e.hex_ed.Thm_GlobalTheory_FlatFibreProduct_exists_unique_of_flat_of_isPushout
-- name    : GlobalTheory.FlatFibreProduct.exists_unique_of_flat_of_isPushout
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:17:43.432722+00:00
-- url     : https://prove2.me/theorems/9eed49b7-2f24-405f-bab1-1a636c33138e
-- title:
--   Flat Fibre Product: exists unique of flat of is Pushout
-- statement:
--   The Flat Fibre Product construction uses the exists unique of flat of is Pushout property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueOfFlatOfIsPushout.lean#L50-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueOfFlatOfIsPushout.lean#L50-L148

import Mathlib
import Definitions.hex_f8.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueOfFlatOfIsPushout
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
open GlobalTheory GlobalTheory.FlatFibreProduct
open TensorProduct

theorem GlobalTheory.FlatFibreProduct.exists_unique_of_flat_of_isPushout : ∀ {A B C D A' B' C' D' : CommRingCat.{0}} (fB : A ⟶ B) (fC : A ⟶ C) (u : B ⟶ D) (v : C ⟶ D) (e : A ⟶ A') (eB : B ⟶ B') (eC : C ⟶ C') (eD : D ⟶ D') (aB : A' ⟶ B') (aC : A' ⟶ C') (u' : B' ⟶ D') (v' : C' ⟶ D'), e.hom.Flat → IsPushout e fB aB eB → IsPushout e fC aC eC → IsPushout e (fB ≫ u) (aB ≫ u') eD → eB ≫ u' = u ≫ eD → eC ≫ v' = v ≫ eD → aB ≫ u' = aC ≫ v' → fB ≫ u = fC ≫ v → (∀ (b : B) (c : C), u.hom b = v.hom c → ∃! a : A, fB.hom a = b ∧ fC.hom a = c) → ∀ (b' : B') (c' : C'), u'.hom b' = v'.hom c' → ∃! a' : A', aB.hom a' = b' ∧ aC.hom a' = c' := by sorry
