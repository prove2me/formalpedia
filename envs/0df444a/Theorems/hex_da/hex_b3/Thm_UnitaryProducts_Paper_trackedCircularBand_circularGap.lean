-- Prove2me | Theorems.hex_da.hex_b3.Thm_UnitaryProducts_Paper_trackedCircularBand_circularGap
-- name    : UnitaryProducts.Paper.trackedCircularBand_circularGap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:32:47.923377+00:00
-- url     : https://prove2.me/theorems/dab3be89-ae42-589e-a113-e5d8f55a54cd
-- title:
--   Paper: tracked Circular Band circular Gap
-- statement:
--   Supports "Let a $C^2$ walk have a band of $m$ eigenvalues on arcs
--   $\{e^{-i\theta}:\alpha(s)<\theta<\beta(s)\}$, with $\alpha<\beta<\alpha+2\pi$ and spectral gap
--   continuous in $s$"
--   (§4.3): a band of a unitary family on moving arcs whose circular gap
--   $\Gamma(W(s))$ is continuous and positive on $[0,1]$ is a tracked circular band
--   (`trackedCircularBand`) with $g = \Gamma$.
--
--   Reading the statement against the paper:
--   * `circularBand W α β` is the band of the family on the arcs (Definition 2.5, `bandData`).
--   * `circularGap (W s) (α s) (β s)` is $\Gamma(W(s))$, measured along the circle. It is an
--     `sInf`, whose junk value `0` on an empty set does not arise under `circularBand`.
--   * Positivity of the gap (`hpos`) is assumed, as in the paper's hypotheses on the band.
--
--   The proof copies the fields of `circularBand` into `trackedCircularBand`, adding `hcont`, `hpos`
--   and the lower-bound clause `circularGap_le_gb`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/TrackedBandGap.lean#L154-L161
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/TrackedBandGap.lean#L154-L161

module
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_76.hex_21.Def_UnitaryProducts_Spectral_TrackedBandGap
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Paper.trackedCircularBand_circularGap (W : ℝ → 𝕄) (α β : ℝ → ℝ) (hW : circularBand W α β)
    (hcont : ContinuousOn (fun s ↦ circularGap (W s) (α s) (β s)) (Icc 0 1))
    (hpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < circularGap (W s) (α s) (β s)) :
    trackedCircularBand W α β (fun s ↦ circularGap (W s) (α s) (β s)) := by sorry
