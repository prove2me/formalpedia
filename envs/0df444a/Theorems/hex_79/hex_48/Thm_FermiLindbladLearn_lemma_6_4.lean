-- Prove2me | Theorems.hex_79.hex_48.Thm_FermiLindbladLearn_lemma_6_4
-- name    : FermiLindbladLearn.lemma_6_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:23.305364+00:00
-- url     : https://prove2.me/theorems/7948cbd9-2001-516d-9b8d-ea902c78d251
-- title:
--   Lemma 6.4 — parallel even-block marginalization: estimators on $U_j$ have the same expectation
-- statement:
--   Let $U_1,\dots,U_q$ be pairwise disjoint mode sets and $\rho_i(\omega_i)$ independently sampled (laws $\mu_i$) even input states on $U_i$ with $\mathbb E_{\omega_i}\rho_i(\omega_i)=2^{-|U_i|}1_{U_i}$. Fix $j$ and compare (i) preparing $\rho_i(\omega_i)$ on every $U_i$ with (ii) preparing $\rho_j(\omega_j)$ on $U_j$ and every other $U_i$ maximally mixed; in both cases the complement is maximally mixed and the same parity-covariant channel $\Phi$ and local measurement $\{M_y\}$ on $U_j$ are applied. Any (integrable) estimator $f(\omega_j,y)$ using only the preparation and measurement records on $U_j$ has the same expectation in (i) and (ii).
--
--   Differences from the source:
--   - encoding: Majorana labels $1,\dots,2m$ on modes $1,\dots,m$, an abstract $2^m$-dimensional CAR representation → 0-indexed labels `Fin (2m)` (mode $j$ carries $2j, 2j+1$) in the published Jordan–Wigner register; reason: every statement is invariant under relabelling and under the choice of CAR representation; same instances
--   - encoding: an even state on $U_i$, the product state on disjoint blocks → an even PSD operator $\rho_i\in A_{U_i}$ with $\mathrm{tr}\,\rho_i=2^{m-|U_i|}$ (the operator $\sigma_i\otimes1$), the product $2^{-(m-\sum|U_i|)}\prod_i\rho_i$; reason: the standard embedding of block states; even operators on disjoint blocks commute, so the product is the joint state
--   - encoding: any estimator using the records on $U_j$ → any $f(\omega_j,y)$ integrable in $\omega_j$ for each outcome, with measurable $\rho_i$; reason: the expectation is defined exactly for such estimators; the condition only excludes undefined cases
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, Lemma 6.4, p. 20

import Mathlib
import Definitions.hex_c0.hex_20.Def_FermiLindbladLearn_Basic

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

namespace FermiLindbladLearn

open MeasureTheory

/-- Lemma 6.4 (Parallel even-block marginalization), arXiv:2610.00448v1, p. 20. Let
`U₁, …, U_q` be pairwise disjoint mode sets and `ρ_i(ω_i)` independently sampled (laws `μ_i`) even
input states on `U_i` (operators in `A_{U_i}`, i.e. `σ_i ⊗ 1` with `tr = 2^{m−|U_i|}`) with
`E_{ω_i} ρ_i(ω_i) = 2^{−|U_i|} 1_{U_i}`. Fix `j` and compare (i) preparing `ρ_i(ω_i)` on every
`U_i` with (ii) preparing `ρ_j(ω_j)` on `U_j` and every other `U_i` maximally mixed; in both cases
the complement is maximally mixed and the same parity-covariant channel `Φ` and local measurement
`{M_y}` on `U_j` are applied. Any (integrable) estimator `f(ω_j, y)` of the preparation and
measurement records on `U_j` has the same expectation in (i) and (ii). -/
theorem lemma_6_4 {m q : ℕ} (U : Fin q → Finset (Fin m))
    (hU : Pairwise fun i i' => Disjoint (U i) (U i'))
    {Ω : Fin q → Type} [∀ i, MeasurableSpace (Ω i)] (μ : (i : Fin q) → Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] (ρ : (i : Fin q) → Ω i → MOp m)
    (hρmeas : ∀ i (a b : Fock m), Measurable (fun ω => ρ i ω a b))
    (hρalg : ∀ i ω, InAlg (U i) (ρ i ω)) (hρeven : ∀ i ω, IsEven (ρ i ω))
    (hρpsd : ∀ i ω, (ρ i ω).PosSemidef) (hρtr : ∀ i ω, (ρ i ω).trace = (2 : ℂ) ^ (m - (U i).card))
    (hρavg : ∀ i (a b : Fock m),
      ∫ ω, ρ i ω a b ∂(μ i) = (((2 : ℂ) ^ (U i).card)⁻¹ • (1 : MOp m)) a b)
    (Φ : SOp m) (hΦ : IsChannel Φ) (hcov : IsParityCov Φ) (j : Fin q)
    {Y : Type} [Fintype Y] (Mpovm : Y → MOp m) (hMalg : ∀ y, InAlg (U j) (Mpovm y))
    (hMpsd : ∀ y, (Mpovm y).PosSemidef) (hMsum : ∑ y, Mpovm y = 1) (f : Ω j → Y → ℝ)
    (hfmeas : ∀ y, Integrable (fun ω => f ω y) (μ j)) :
    let c : ℂ := ((2 : ℂ) ^ (m - ∑ i, (U i).card))⁻¹
    ∫ ω, ∑ y, f (ω j) y *
        (Mpovm y * app Φ (c • (List.ofFn (fun i => ρ i (ω i))).prod)).trace.re ∂(Measure.pi μ) =
      ∫ ωj, ∑ y, f ωj y *
        (Mpovm y * app Φ (c • (List.ofFn (fun i => if i = j then ρ j ωj
          else ((2 : ℂ) ^ (U i).card)⁻¹ • (1 : MOp m))).prod)).trace.re ∂(μ j) := by sorry

end FermiLindbladLearn
