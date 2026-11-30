-- Prove2me | Theorems.hex_ad.hex_e4.Thm_GlobalTheory_FinrankComp_finrank_comp_field
-- name    : GlobalTheory.FinrankComp.finrank_comp_field
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:57:53.224692+00:00
-- url     : https://prove2.me/theorems/ade4a613-ac93-45ea-9601-dfcbd10184af
-- title:
--   Finrank Comp: finrank comp field
-- statement:
--   The Finrank Comp construction uses the finrank comp field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankEqMulOfRankAtStalk.lean#L22-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankEqMulOfRankAtStalk.lean#L22-L52

import Mathlib
import Definitions.hex_5f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEqMulOfRankAtStalk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.FinrankComp

theorem GlobalTheory.FinrankComp.finrank_comp_field {X Y : Scheme.{0}} (K : CommRingCat.{0}) (hK : IsField K)
    (φ : X ⟶ Y) (ψ : Y ⟶ Spec K) [IsFinite φ] [Flat φ] [IsFinite ψ] [Flat ψ] (d : ℕ)
    (h : ∀ y, φ.finrank y = d) (z : Spec K) : (φ ≫ ψ).finrank z = d * ψ.finrank z := by sorry
