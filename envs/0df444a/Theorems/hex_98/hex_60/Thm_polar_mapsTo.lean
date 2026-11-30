-- Prove2me | Theorems.hex_98.hex_60.Thm_polar_mapsTo
-- name    : polar_mapsTo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:45:59.328763+00:00
-- url     : https://prove2.me/theorems/9860dc08-7687-5116-8d17-2b40e0d9baf6
-- title:
--   polar maps To: polar maps To
-- statement:
--   The polar maps To construction uses the polar maps To property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1707-L1713
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1707-L1713

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k R : ℝ} {ψ : ℂ → ℂ}

theorem polar_mapsTo {R ρ δ : ℝ} (h0 : 0 < ρ - δ) (h1 : ρ + δ < R) :
    MapsTo (fun p : ℝ × ℝ => (p.1 : ℂ) * cexp (p.2 * I)) (Icc (ρ - δ) (ρ + δ) ×ˢ Icc 0 (2 * π))
      (ball (0 : ℂ) R) := by sorry
