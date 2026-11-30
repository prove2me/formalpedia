-- Prove2me | Theorems.hex_4a.hex_f8.Thm_GlobalTheory_T_existsUnique_preimage_pair_of_pushout_of_compat
-- name    : GlobalTheory.T.existsUnique_preimage_pair_of_pushout_of_compat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:18:22.7133+00:00
-- url     : https://prove2.me/theorems/4af8f523-0b37-43af-9fa3-68ec3e899f49
-- title:
--   T: exists Unique preimage pair of pushout of compat
-- statement:
--   The T construction uses the exists Unique preimage pair of pushout of compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueOfFlatOfIsPushoutStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueOfFlatOfIsPushoutStatement.lean#L6-L7

import Mathlib
import Definitions.hex_f8.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueOfFlatOfIsPushout
import Mathlib
import Definitions.hex_fd.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueOfFlatOfIsPushoutStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.existsUnique_preimage_pair_of_pushout_of_compat : ∀ {A B C D A' B' C' D' : CommRingCat.{0}} (fB : A ⟶ B) (fC : A ⟶ C) (u : B ⟶ D) (v : C ⟶ D) (e : A ⟶ A') (eB : B ⟶ B') (eC : C ⟶ C') (eD : D ⟶ D') (aB : A' ⟶ B') (aC : A' ⟶ C') (u' : B' ⟶ D') (v' : C' ⟶ D'), e.hom.Flat → IsPushout e fB aB eB → IsPushout e fC aC eC → IsPushout e (fB ≫ u) (aB ≫ u') eD → eB ≫ u' = u ≫ eD → eC ≫ v' = v ≫ eD → aB ≫ u' = aC ≫ v' → fB ≫ u = fC ≫ v → (∀ (b : B) (c : C), u.hom b = v.hom c → ∃! a : A, fB.hom a = b ∧ fC.hom a = c) → ∀ (b' : B') (c' : C'), u'.hom b' = v'.hom c' → ∃! a' : A', aB.hom a' = b' ∧ aC.hom a' = c' := by sorry
