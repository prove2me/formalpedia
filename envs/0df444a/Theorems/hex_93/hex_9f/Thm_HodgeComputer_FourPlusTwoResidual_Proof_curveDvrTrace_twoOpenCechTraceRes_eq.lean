-- Prove2me | Theorems.hex_93.hex_9f.Thm_HodgeComputer_FourPlusTwoResidual_Proof_curveDvrTrace_twoOpenCechTraceRes_eq
-- name    : HodgeComputer.FourPlusTwoResidual.Proof.curveDvrTrace_twoOpenCechTraceRes_eq
-- status  : Proved
-- author  : @benediamond
-- created : 2026-12-02T16:07:52.440789+00:00
-- url     : https://prove2.me/theorems/939fc23e-8d63-5da7-b49b-ba3b88f90534
-- title:
--   HodgeComputer lemma: curveDvrTrace twoOpenCechTraceRes eq
-- statement:
--   Formal theorem `HodgeComputer.FourPlusTwoResidual.Proof.curveDvrTrace_twoOpenCechTraceRes_eq` in the `four-plus-two-residual` algebraic Čech–de Rham and Gauss–Manin Hodge certificate proof.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptCurveDvrTrace.lean

import Definitions.hex_55.hex_fe.Def_HodgeComputerFPT_CurveDvrTrace_TwoOpen

open scoped Polynomial LaurentPolynomial
open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham FptCech

universe u

theorem HodgeComputer.FourPlusTwoResidual.Proof.curveDvrTrace_twoOpenCechTraceRes_eq
    {K D F M : Type u} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
    [Field F] [Field M]
    [Algebra K D] [Algebra K F] [Algebra K M]
    [Algebra D F] [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra F M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K F M] [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M] [IsScalarTower D[T;T⁻¹] F M]
    [IsScalarTower D[X] D[T;T⁻¹] M]
    [IsFractionRing D[X] F] [IsFractionRing D[T;T⁻¹] F]
    [FiniteDimensional F M]
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    {X : Scheme.{u}} [X.IsSeparated] (sX : X ⟶ Spec (CommRingCat.of K))
    {U₀ Uinf : X.Opens} (hU₀ : IsAffineOpen U₀) (hUinf : IsAffineOpen Uinf)
    [Algebra D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf))] [Algebra (Sec sX (U₀ ⊓ Uinf)) M]
    [IsScalarTower K D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf))]
    [IsScalarTower K (Sec sX (U₀ ⊓ Uinf)) M]
    [IsScalarTower D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf)) M]
    [Algebra.IsIntegral D[T;T⁻¹] (Sec sX (U₀ ⊓ Uinf))]
    [Algebra D[X] (Sec sX U₀)] [Algebra (Sec sX U₀) M]
    [IsScalarTower K D[X] (Sec sX U₀)] [IsScalarTower K (Sec sX U₀) M]
    [IsScalarTower D[X] (Sec sX U₀) M] [Algebra.IsIntegral D[X] (Sec sX U₀)]
    (hres₀ : (IsScalarTower.toAlgHom K (Sec sX (U₀ ⊓ Uinf)) M).comp (secRes sX inf_le_left) =
      IsScalarTower.toAlgHom K (Sec sX U₀) M)
    [Algebra (Sec sX Uinf) M] [IsScalarTower K (Sec sX Uinf) M]
    (φinf : D[X] →ₐ[K] Sec sX Uinf)
    (hintInf : ∀ b : Sec sX Uinf, @IsIntegral D[X] (Sec sX Uinf) _ _ φinf.toRingHom.toAlgebra b)
    (hresInf : (IsScalarTower.toAlgHom K (Sec sX (U₀ ⊓ Uinf)) M).comp (secRes sX inf_le_right) =
      IsScalarTower.toAlgHom K (Sec sX Uinf) M)
    (hcompatInf : (IsScalarTower.toAlgHom K (Sec sX Uinf) M).comp φinf =
      (IsScalarTower.toAlgHom K D[T;T⁻¹] M).comp (toLaurentInvAlgHom K D))
    {m : ℕ} (W : Fin m → X.Opens) (hWaff : ∀ i, IsAffineOpen (W i))
    (hWcov : ⨆ i : Fin m, W i = ⊤)
    {c c' : cechObj sX W 2 1} (hc : cechDiff sX W 2 1 c = 0)
    (e : cechObj sX W 2 0) (hdiff : c' - c = cechDiff sX W 2 0 e)
    (L' : TwoOpenLift sX U₀ Uinf W 2 c') :
    twoOpenCechTraceRes (K := K) (D := D) (F := F) (M := M) bD sX hU₀ hUinf W hWaff hWcov c hc =
      laurentTraceRes (K := K) (D := D) (F := F) (M := M) bD (Sec sX (U₀ ⊓ Uinf)) L'.θ₀inf := by
  sorry
