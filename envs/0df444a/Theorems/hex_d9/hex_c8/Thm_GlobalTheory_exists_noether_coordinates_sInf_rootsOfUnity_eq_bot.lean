-- Prove2me | Theorems.hex_d9.hex_c8.Thm_GlobalTheory_exists_noether_coordinates_sInf_rootsOfUnity_eq_bot
-- name    : GlobalTheory.exists_noether_coordinates_sInf_rootsOfUnity_eq_bot
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:50:30.195136+00:00
-- url     : https://prove2.me/theorems/d9c8398b-a657-5ce9-bea1-bd7906dce46d
-- title:
--   Global Theory: exists noether coordinates s Inf roots Of Unity eq bot
-- statement:
--   The Global Theory construction uses the exists noether coordinates s Inf roots Of Unity eq bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNoetherCoordinatesSInfRootsOfUnityEqBot.lean#L54-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNoetherCoordinatesSInfRootsOfUnityEqBot.lean#L54-L91

import Mathlib
import Definitions.hex_c2.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherCoordinatesSInfRootsOfUnityEqBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.exists_noether_coordinates_sInf_rootsOfUnity_eq_bot :
    ∀ (F R : Type) [Field F] [CharZero F] [CommRing R] [IsDomain R] [Algebra F R]
      [Algebra.FiniteType F R],
    ∃ (d : ℕ) (t : Fin d → R),
      (∀ r : R, ∃ p : Polynomial (MvPolynomial (Fin d) F), p.Monic ∧
        p.eval₂ (MvPolynomial.aeval t).toRingHom r = 0) ∧
      sInf {m : Ideal R | m.IsMaximal ∧ ∀ j, ∃ n : ℕ, 0 < n ∧ t j ^ n - 1 ∈ m} = ⊥ := by sorry
