-- Prove2me | Theorems.hex_9f.hex_a2.Thm_HodgeComputer_FourPlusTwoResidual_Proof_curveDvrTrace_ufd_regular
-- name    : HodgeComputer.FourPlusTwoResidual.Proof.curveDvrTrace_ufd_regular
-- status  : Proved
-- author  : @benediamond
-- created : 2026-12-02T16:03:54.111076+00:00
-- url     : https://prove2.me/theorems/9fa28403-dfce-5d08-86ac-db832738f330
-- title:
--   # Part 2: Height-1 Prime Intersection for UFDs & Laurent 2-Form Trace Regularity -/
-- statement:
--   Formal theorem `HodgeComputer.FourPlusTwoResidual.Proof.curveDvrTrace_ufd_regular` in the `four-plus-two-residual` algebraic Čech–de Rham and Gauss–Manin Hodge certificate proof.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptCurveDvrTrace.lean

import Definitions.hex_74.hex_83.Def_HodgeComputerFPT_CurveDvrTrace_Base

open HodgeComputer.CechDeRham FptCech

universe u

theorem HodgeComputer.FourPlusTwoResidual.Proof.curveDvrTrace_ufd_regular
    {K A₀ A F M : Type u} [Field K] [CharZero K]
    [CommRing A₀] [IsDomain A₀] [UniqueFactorizationMonoid A₀]
    [CommRing A] [IsDomain A] [Field F] [Field M]
    [Algebra K A₀] [Algebra K A] [Algebra K F] [Algebra K M]
    [Algebra A₀ A] [Algebra A₀ F] [Algebra A F] [Algebra F M] [Algebra A₀ M] [Algebra A M]
    [IsScalarTower K A₀ A] [IsScalarTower K A₀ F] [IsScalarTower K A F]
    [IsScalarTower K F M] [IsScalarTower K A₀ M] [IsScalarTower K A M]
    [IsScalarTower A₀ A F] [IsScalarTower A₀ F M] [IsScalarTower A F M] [IsScalarTower A₀ A M]
    {g : A₀} (hg : g ≠ 0) [IsLocalization.Away g A]
    [IsFractionRing A₀ F] [IsFractionRing A F]
    [FiniteDimensional F M]
    [Module.Free A₀ (KaehlerDifferential K A₀)]
    (B : Type u) [CommRing B] [Algebra K B] [Algebra A B] [Algebra B M]
    [IsScalarTower K A B] [IsScalarTower K B M] [IsScalarTower A B M]
    [Algebra.IsIntegral A B]
    (p : ℕ) (θ : deRhamModule K B p) :
    have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
    have : Algebra.IsSeparable F M := inferInstance
    deRhamTrace K F M p (deRhamMap (IsScalarTower.toAlgHom K B M) p θ) ∈
      LinearMap.range (deRhamMap (IsScalarTower.toAlgHom K A F) p) := by
  sorry
