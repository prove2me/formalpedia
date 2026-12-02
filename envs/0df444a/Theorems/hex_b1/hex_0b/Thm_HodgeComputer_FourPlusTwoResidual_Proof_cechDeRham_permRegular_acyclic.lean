-- Prove2me | Theorems.hex_b1.hex_0b.Thm_HodgeComputer_FourPlusTwoResidual_Proof_cechDeRham_permRegular_acyclic
-- name    : HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_permRegular_acyclic
-- status  : Proved
-- author  : @benediamond
-- created : 2026-12-02T16:02:27.35315+00:00
-- url     : https://prove2.me/theorems/b10b6953-0ac1-5e64-939c-4f9c7b2f93c6
-- title:
--   HodgeComputer lemma: cechDeRham permRegular acyclic
-- statement:
--   Formal theorem `HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_permRegular_acyclic` in the `four-plus-two-residual` algebraic Čech–de Rham and Gauss–Manin Hodge certificate proof.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/PermRegular.lean

import Definitions.hex_43.hex_14.Def_HodgeComputerFormal_CechDeRham_PermRegular_Core

open HodgeComputer.CechDeRham

universe u v

theorem HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_permRegular_acyclic
    {K : Type u} [Field K] [CharZero K]
    {A : Type u} [CommRing A] [Algebra K A]
    {c : ℕ} {t : Fin c → A} (hreg : IsPermRegular A t)
    {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
    (b : Module.Basis (Fin c ⊕ ι) A (KaehlerDifferential K A))
    (hb : ∀ i : Fin c, b (Sum.inl i) = KaehlerDifferential.D K A (t i))
    (p : ℕ) (hp : p < c) :
    Subsingleton ((localDeRhamComplex K A t).H (Int.ofNat p)) := by
  sorry
