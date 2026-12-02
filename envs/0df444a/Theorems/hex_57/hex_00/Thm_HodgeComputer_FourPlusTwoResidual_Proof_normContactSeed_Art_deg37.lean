-- Prove2me | Theorems.hex_57.hex_00.Thm_HodgeComputer_FourPlusTwoResidual_Proof_normContactSeed_Art_deg37
-- name    : HodgeComputer.FourPlusTwoResidual.Proof.normContactSeed_Art_deg37
-- status  : Proved
-- author  : @benediamond
-- created : 2026-12-02T15:55:46.146502+00:00
-- url     : https://prove2.me/theorems/57000a25-c47e-5add-b449-96f2a8eb6509
-- title:
--   HodgeComputer lemma: normContactSeed Art deg37
-- statement:
--   Formal theorem `HodgeComputer.FourPlusTwoResidual.Proof.normContactSeed_Art_deg37` in the `four-plus-two-residual` algebraic Čech–de Rham and Gauss–Manin Hodge certificate proof.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptNormContactSeed.lean

import Definitions.hex_04.hex_08.Def_HodgeComputerFPT_NormContactSeed

open scoped BigOperators

theorem HodgeComputer.FourPlusTwoResidual.Proof.normContactSeed_Art_deg37 {K : Type*} [Field K] [CharZero K]
    (e : FptMonomials.Exp) (he : e 0 + e 1 + e 2 + e 3 = 37) :
    ∃ q : Fin 4 → MvPolynomial (Fin 4) K,
      (∀ j, (q j).IsHomogeneous (37 - FptNormContactSeed.degs_Art j)) ∧
      MvPolynomial.monomial e (1 : K) =
        ∑ j : Fin 4, q j * MvPolynomial.map (Int.castRingHom K) (FptNormContactSeed.gensZ_Art j) := by
  sorry
