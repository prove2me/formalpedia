-- Prove2me | Theorems.hex_c1.hex_90.Thm_GlobalTheory_comap_eq_of_height_one_of_flat
-- name    : GlobalTheory.comap_eq_of_height_one_of_flat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:24:51.363385+00:00
-- url     : https://prove2.me/theorems/c190662a-2418-4292-aed7-32130e5a9c4b
-- title:
--   Global Theory: comap eq of height one of flat
-- statement:
--   The Global Theory construction uses the comap eq of height one of flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeightOneComapMinimal.lean#L6-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeightOneComapMinimal.lean#L6-L56

import Mathlib
import Definitions.hex_62.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeightOneComapMinimal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory

theorem GlobalTheory.comap_eq_of_height_one_of_flat {A B R : Type} [CommRing A] [IsDomain A] [CommRing B]
    [IsNoetherianRing B] [CommRing R] [IsNoetherianRing R] (ι : A →+* B) (ψ : B →+* R)
    (hι : ι.Flat) (hψ : ψ.Flat) (Q : Ideal R) [Q.IsPrime] (hQ : Q.height = 1)
    (hq : Q.comap (ψ.comp ι) ≠ ⊥) (P : Ideal B) (hP : P.IsPrime)
    (hPq : (Q.comap (ψ.comp ι)).map ι ≤ P) (hPQ : P ≤ Q.comap ψ) : P = Q.comap ψ := by sorry
