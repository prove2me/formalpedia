-- Prove2me | Theorems.hex_9d.hex_36.Thm_HodgeComputer_FourPlusTwoResidual_Proof_cechDeRham_purityCech_augExact
-- name    : HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_purityCech_augExact
-- status  : Proved
-- author  : @benediamond
-- created : 2026-12-02T16:09:18.807843+00:00
-- url     : https://prove2.me/theorems/9d3640fa-b8ea-5a20-832a-423958e61aa4
-- title:
--   HodgeComputer lemma: cechDeRham purityCech augExact
-- statement:
--   Formal theorem `HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_purityCech_augExact` in the `four-plus-two-residual` algebraic Čech–de Rham and Gauss–Manin Hodge certificate proof.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/PurityCech.lean

import Definitions.hex_bf.hex_f3.Def_HodgeComputerFormal_CechDeRham_PurityCech_AugCech

open HodgeComputer.CechDeRham

universe u

theorem HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_purityCech_augExact (c : ℕ) {A : Type u} [CommRing A] {t : Fin c → A}
    (hreg : IsPermRegular A t) :
    (0 < c → ∀ f : algAugCechObj t 0, algAugCechD t 0 f = 0 → f = 0) ∧
    (∀ r : ℕ, r + 1 < c → ∀ f : algAugCechObj t (r + 1), algAugCechD t (r + 1) f = 0 →
      ∃ g : algAugCechObj t r, algAugCechD t r g = f) := by
  sorry
