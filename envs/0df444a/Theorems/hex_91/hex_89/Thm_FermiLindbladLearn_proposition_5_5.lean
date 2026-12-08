-- Prove2me | Theorems.hex_91.hex_89.Thm_FermiLindbladLearn_proposition_5_5
-- name    : FermiLindbladLearn.proposition_5_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:55:53.192319+00:00
-- url     : https://prove2.me/theorems/9189549e-de88-5361-8428-3a2ada3e53c0
-- title:
--   Proposition 5.5 — pair-block process-shadow estimator: $\mathbb EZ_{P,Q}=2^{-|W|}\mathrm{tr}[P\Phi(Q)]$, $\mathbb EZ_{P,Q}^2\le7^{w(P)+w(Q)}$
-- statement:
--   Fix an input pairing $p_{\mathrm{in}}$ and an output pairing $p_{\mathrm{out}}$ of the modes of $W$, and a parity-covariant channel $\Phi$ on the CAR algebra of $W$. Let $P=s_P\Gamma_{A_P}$ be a $p_{\mathrm{out}}$-compatible and $Q=s_Q\Gamma_{A_Q}$ a $p_{\mathrm{in}}$-compatible Hermitian Majorana monomial. In one shot, for every input block draw independently a uniform axis $R_b\in\mathcal E^{\mathrm{ev}}_b$ and a uniform sign $S_b$, prepare $\prod_b(1+S_bR_b)/4$, evolve under $\Phi$, and for every output block draw a uniform axis $L_a\in\mathcal E^{\mathrm{ev}}_a$ and measure it (Born rule). The variable $Z_{P,Q}$ of (49) satisfies $\mathbb EZ_{P,Q}=2^{-|W|}\mathrm{tr}[P\Phi(Q)]$ (47) and $\mathbb EZ_{P,Q}^2\le7^{w_{p_{\mathrm{out}}}(P)+w_{p_{\mathrm{in}}}(Q)}$ (48).
--
--   Differences from the source:
--   - encoding: Majorana labels $1,\dots,2m$ on modes $1,\dots,m$, an abstract $2^m$-dimensional CAR representation → 0-indexed labels `Fin (2m)` (mode $j$ carries $2j, 2j+1$) in the published Jordan–Wigner register; reason: every statement is invariant under relabelling and under the choice of CAR representation; same instances
--   - encoding: the random experiment $(R,S,L,Y)$ of one shot → uniform axis-and-sign seeds `axisSeeds pin pout` and Born-rule outcomes (`seedExpect`); reason: the same finite probability law
--   - encoding: $W$ with an even number of modes, Hermitian Majorana monomials → the $n$ modes of a register with perfect pairings; $P=s_P\Gamma_{A_P}$, $s_P=\pm1$; reason: same objects; the existence of a perfect pairing forces $n$ even
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, Proposition 5.5, p. 15

import Mathlib
import Definitions.hex_9b.hex_29.Def_FermiLindbladLearn_Shadow

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

namespace FermiLindbladLearn

/-- Proposition 5.5 (Pair-block process-shadow estimator), arXiv:2610.00448v1, p. 15. Fix an input
pairing `p_in` and an output pairing `p_out` of the `n` modes of `W`, and a parity-covariant
channel `Φ` on the CAR algebra of `W`. Let `P = s_P Γ_{A_P}` be a `p_out`-compatible and
`Q = s_Q Γ_{A_Q}` a `p_in`-compatible Hermitian Majorana monomial (`s_P, s_Q = ±1`). In one shot,
independently for every input block draw a uniform axis `R_b ∈ ℰ^{ev}_b` and a uniform sign `S_b`,
prepare `∏_b (1 + S_b R_b)/4`, evolve under `Φ`, and for every output block draw a uniform axis
`L_a ∈ ℰ^{ev}_a` and measure it (Born rule). The variable `Z_{P,Q}` of (49) satisfies
(47) `E Z_{P,Q} = 2^{−|W|} tr[P Φ(Q)]` and (48) `E Z_{P,Q}² ≤ 7^{w_{p_out}(P) + w_{p_in}(Q)}`. -/
theorem proposition_5_5 {n : ℕ} (pin pout : Finset (Finset (Fin n)))
    (hpin : IsPairing Finset.univ pin) (hpout : IsPairing Finset.univ pout)
    (Φ : SOp n) (hΦ : IsChannel Φ) (hcov : IsParityCov Φ)
    (sP sQ : ℤ) (hsP : sP = 1 ∨ sP = -1) (hsQ : sQ = 1 ∨ sQ = -1) (AP AQ : Lab n)
    (hP : Compatible pout AP) (hQ : Compatible pin AQ) :
    ((seedExpect (axisSeeds pin pout) (fun a => shotSetting (pin, pout) a 0) Φ
        (Zstat (pin, pout) sP AP sQ AQ) : ℝ) : ℂ) =
      ((2 : ℂ) ^ n)⁻¹ * (((sP : ℂ) • Gam n AP) * app Φ ((sQ : ℂ) • Gam n AQ)).trace ∧
    seedExpect (axisSeeds pin pout) (fun a => shotSetting (pin, pout) a 0) Φ
        (fun a y => Zstat (pin, pout) sP AP sQ AQ a y ^ 2) ≤
      (7 : ℝ) ^ (wgt pout AP + wgt pin AQ) := by sorry

end FermiLindbladLearn
