-- Prove2me | Theorems.hex_9a.hex_ac.Thm_WeilConjectures_CurveTrace_Twist_trace_pow_torsion_mixed_root
-- name    : WeilConjectures.CurveTrace.Twist.trace_pow_torsion_mixed_root
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T15:07:21.1794+00:00
-- url     : https://prove2.me/theorems/9aac0e0d-c171-5e80-95d9-9de81606c000
-- title:
--   Under the hypotheses stated below, the trace of the $n$-th power of a mixed Frobenius on $\ell^\mu$-torsion of $\operatorname{Pic}^0$ is $q^n+1$ minus the number of fixed places, $q=p^{er}$
-- statement:
--   Let $k$ be a finite field, $K$ an algebraically closed field that is a $k$-algebra, $F_0$ a field that is a $k$-algebra satisfying `IsCurveOver k F₀`, and $F$ a field that is a $K$-algebra satisfying `IsCurveOver K F` and an $F_0$-algebra, with compatible $k$-algebra structures (scalar towers $k\to F_0\to F$ and $k\to K\to F$). Let $p$ be a prime number such that $k$, $K$ and $F$ have characteristic $p$, $e$ a natural number such that $k$ has $p^e$ elements, and $o>0$, $r>0$ natural numbers. Let $\theta$ be a $k$-algebra automorphism of $F_0$ with $\theta^o=1$, and $\psi\colon F\to F$ a $K$-algebra homomorphism, integral as a ring homomorphism ($h_{\psi i}$), such that $\psi(x)=\theta(x)^{p^{er}}$ for every $x\in F_0$ (viewed in $F$) ($h_\psi$). Suppose that $F_0$ is generated as a field over $k$ by a finite set ($h_{fg}$), and that the image of $F_0$ generates $F$ as a field over $K$ ($h_{gen}$). Let $\ell$ be a prime number whose image in $K$ is nonzero, $\mu>0$ a natural number, and $T$ a $\mathbb Z/\ell^\mu$-linear endomorphism of the $\ell^\mu$-torsion `Pic0.torsion K F (ℓ ^ μ)` of the degree-zero divisor class group, which sends the class of every divisor $D$ of degree zero (with torsion class) to the class of the pushforward `Divisor.pushforwardAlong ψ hψi D` ($h_T$). Let $n>0$ be a natural number.
--
--   Then, in $\mathbb Z/\ell^\mu$,
--   $$\operatorname{tr}(T^n)=(p^{er})^n+1-N_n,$$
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
import Definitions.hex_2a.hex_9a.Def_WeilConjectures_CurveTrace_TwistRootModel
set_option autoImplicit false

set_option autoImplicit false
open IntermediateField AlgebraicCurve
open WeilConjectures.CurveTrace.Twist
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type} {K : Type} {F₀ F : Type u} [Field k] [Finite k] [Field K] [IsAlgClosed K]
  [Field F₀] [Field F] [Algebra k F₀] [Algebra k K] [Algebra K F] [Algebra F₀ F] [Algebra k F]
  [IsScalarTower k F₀ F] [IsScalarTower k K F]
  (p : ℕ) [Fact p.Prime] [CharP k p] [CharP K p] [CharP F p] (e : ℕ) (he : Nat.card k = p ^ e)
  (o : ℕ) (ho : 0 < o) (r : ℕ) (hr : 0 < r)
  (θ : F₀ ≃ₐ[k] F₀) (hθo : θ ^ o = 1) (ψ : F →ₐ[K] F)
  (hψ : ∀ x : F₀, ψ (algebraMap F₀ F x) = (algebraMap F₀ F (θ x)) ^ (p ^ (e * r)))
local notation "𝔼" => WeilConjectures.CurveTrace.Twist.rootConstants (k := k) (K := K) p e he o r
local notation "ℂ₀" => WeilConjectures.CurveTrace.Twist.rootModel (k := k) (K := K) (F₀ := F₀) (F := F) p e he o r
local notation "𝕊" => WeilConjectures.CurveTrace.Twist.rootSub (k := k) (K := K) (F₀ := F₀) (F := F) p e he o r
variable [IsCurveOver k F₀] [IsCurveOver K F]
  (hfg : ∃ s : Finset F₀, adjoin k (s : Set F₀) = ⊤)
  (hgen : adjoin K (Set.range (algebraMap F₀ F)) = ⊤) (hψi : ψ.toRingHom.IsIntegral)
  (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : K) ≠ 0) (μ : ℕ) (hμ : 0 < μ)
  (T : Pic0.torsion K F (ℓ ^ μ) →ₗ[ZMod (ℓ ^ μ)] Pic0.torsion K F (ℓ ^ μ))
  (hT : ∀ (D : Divisor.degZero (K := K) (F := F))
      (hD : Pic0.mk D ∈ Pic0.torsion K F (ℓ ^ μ)),
      ((T ⟨Pic0.mk D, hD⟩ : Pic0.torsion K F (ℓ ^ μ)) : Pic0 K F) =
        Pic0.mk ⟨Divisor.pushforwardAlong ψ hψi D, Divisor.pushforwardAlong_mem_degZero ψ hψi D.2⟩)
include he ho hr hψ hθo hfg hgen hℓ hμ hT

theorem WeilConjectures.CurveTrace.Twist.trace_pow_torsion_mixed_root (n : ℕ) (hn : 0 < n) :
    LinearMap.trace (ZMod (ℓ ^ μ)) (Pic0.torsion K F (ℓ ^ μ)) (T ^ n) =
      ((p ^ (e * r) : ℕ) : ZMod (ℓ ^ μ)) ^ n + 1 -
        (Nat.card (Function.fixedPoints (Place.restrictAlong ψ hψi)^[n]) : ZMod (ℓ ^ μ)) := by sorry
