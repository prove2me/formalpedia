-- Prove2me | Theorems.hex_5b.hex_aa.Thm_GlobalTheory_T_height_one_comap_minimal
-- name    : GlobalTheory.T.height_one_comap_minimal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:25:59.958416+00:00
-- url     : https://prove2.me/theorems/5baab014-c371-41a1-a6ae-9eede4ee478a
-- title:
--   T: height one comap minimal
-- statement:
--   The T construction uses the height one comap minimal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeightOneComapMinimalStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeightOneComapMinimalStatement.lean#L6-L7

import Mathlib
import Definitions.hex_62.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeightOneComapMinimal
import Mathlib
import Definitions.hex_cd.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeightOneComapMinimalStatement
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

theorem GlobalTheory.T.height_one_comap_minimal : ∀ {A B R : Type} [CommRing A] [IsDomain A] [CommRing B] [IsNoetherianRing B] [CommRing R] [IsNoetherianRing R] (ι : A →+* B) (ψ : B →+* R), ι.Flat → ψ.Flat → ∀ (Q : Ideal R) [Q.IsPrime], Q.height = 1 → Q.comap (ψ.comp ι) ≠ ⊥ → ∀ P : Ideal B, P.IsPrime → (Q.comap (ψ.comp ι)).map ι ≤ P → P ≤ Q.comap ψ → P = Q.comap ψ := by sorry
