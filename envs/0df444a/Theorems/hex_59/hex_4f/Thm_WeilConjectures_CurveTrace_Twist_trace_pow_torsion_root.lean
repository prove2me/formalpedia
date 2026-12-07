-- Prove2me | Theorems.hex_59.hex_4f.Thm_WeilConjectures_CurveTrace_Twist_trace_pow_torsion_root
-- name    : WeilConjectures.CurveTrace.Twist.trace_pow_torsion_root
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T15:06:55.929906+00:00
-- url     : https://prove2.me/theorems/594faf7f-9ca1-5e24-a004-1648b2dcfeb8
-- title:
--   Under the hypotheses stated below, the trace of the $n$-th power of a twisted Frobenius on $\ell^\mu$-torsion of $\operatorname{Pic}^0$ is $q^n+1$ minus the number of fixed places, $q=p^m$
-- statement:
--   Let $k$ be a finite field, $K$ an algebraically closed field that is a $k$-algebra, $F_0$ a field that is a $k$-algebra satisfying `IsCurveOver k F₀`, and $F$ a field that is a $K$-algebra satisfying `IsCurveOver K F` and an $F_0$-algebra, with compatible $k$-algebra structures (scalar towers $k\to F_0\to F$ and $k\to K\to F$). Let $p$ be a prime number such that $F_0$ and $k$ have characteristic $p$, and $m$, $o$ natural numbers with $o>0$, $m>0$ and $|k|=(p^m)^o$. Let $\gamma$ be a ring automorphism of $F_0$ such that $\gamma^o=1$ and $\gamma(a)^{p^m}=a$ for every $a\in k$ (viewed in $F_0$). Suppose that $F_0$ is generated as a field over $k$ by a finite set ($h_{fg}$), and that the image of $F_0$ generates $F$ as a field over $K$ ($h_{gen}$). Let $\psi\colon F\to F$ be a $K$-algebra homomorphism, integral as a ring homomorphism ($h_{\psi i}$), such that $\psi(x)=\gamma(x)^{p^m}$ for every $x\in F_0$ (viewed in $F$) ($h_\psi$). Let $\ell$ be a prime number whose image in $K$ is nonzero, $\mu>0$ a natural number, and $T$ a $\mathbb Z/\ell^\mu$-linear endomorphism of the $\ell^\mu$-torsion `Pic0.torsion K F (ℓ ^ μ)` of the degree-zero divisor class group, which sends the class of every divisor $D$ of degree zero (with torsion class) to the class of the pushforward `Divisor.pushforwardAlong ψ hψi D` ($h_T$). Let $n>0$ be a natural number.
--
--   Then, in $\mathbb Z/\ell^\mu$,
--   $$\operatorname{tr}(T^n)=(p^m)^n+1-N_n,$$
--   where $N_n$ is the number of places of $F$ over $K$ fixed by the $n$-th iterate of `Place.restrictAlong ψ hψi`.
-- source:
--   Auxiliary statement of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Unramified.Field
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
set_option autoImplicit false

set_option autoImplicit false
open IntermediateField AlgebraicCurve
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type} {K : Type*} {F₀ F : Type u} [Field k] [Fintype k] [Field K] [IsAlgClosed K]
  [Field F₀] [Field F] [Algebra k F₀] [Algebra k K] [Algebra K F] [Algebra F₀ F] [Algebra k F]
  [IsScalarTower k F₀ F] [IsScalarTower k K F] [IsCurveOver k F₀] [IsCurveOver K F]
  (p : ℕ) [Fact p.Prime] [CharP F₀ p] [CharP k p] (m o : ℕ) (ho : 0 < o)
  (hcard : Fintype.card k = (p ^ m) ^ o) (hm : 0 < m)
  (γ : RingAut F₀) (hγo : γ ^ o = 1)
  (hγk : ∀ a : k, (γ (algebraMap k F₀ a)) ^ (p ^ m) = algebraMap k F₀ a)
  (hfg : ∃ s : Finset F₀, adjoin k (s : Set F₀) = ⊤)
  (hgen : adjoin K (Set.range (algebraMap F₀ F)) = ⊤)
  (ψ : F →ₐ[K] F) (hψi : ψ.toRingHom.IsIntegral)
  (hψ : ∀ x : F₀, ψ (algebraMap F₀ F x) = algebraMap F₀ F ((γ x) ^ (p ^ m)))
  (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : K) ≠ 0) (μ : ℕ) (hμ : 0 < μ)
  (T : Pic0.torsion K F (ℓ ^ μ) →ₗ[ZMod (ℓ ^ μ)] Pic0.torsion K F (ℓ ^ μ))
  (hT : ∀ (D : Divisor.degZero (K := K) (F := F))
      (hD : Pic0.mk D ∈ Pic0.torsion K F (ℓ ^ μ)),
      ((T ⟨Pic0.mk D, hD⟩ : Pic0.torsion K F (ℓ ^ μ)) : Pic0 K F) =
        Pic0.mk ⟨Divisor.pushforwardAlong ψ hψi D, Divisor.pushforwardAlong_mem_degZero ψ hψi D.2⟩)
include ho hcard hm hγo hγk hfg hgen hψ hℓ hμ hT

theorem WeilConjectures.CurveTrace.Twist.trace_pow_torsion_root (n : ℕ) (hn : 0 < n) :
    LinearMap.trace (ZMod (ℓ ^ μ)) (Pic0.torsion K F (ℓ ^ μ)) (T ^ n) =
      ((p ^ m : ℕ) : ZMod (ℓ ^ μ)) ^ n + 1 -
        (Nat.card (Function.fixedPoints (Place.restrictAlong ψ hψi)^[n]) : ZMod (ℓ ^ μ)) := by sorry
