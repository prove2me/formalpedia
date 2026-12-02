-- Prove2me | Theorems.hex_71.hex_8b.Thm_UnitaryProducts_Paper_rounded_duhamel_quarter
-- name    : UnitaryProducts.Paper.rounded_duhamel_quarter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:59:58.744179+00:00
-- url     : https://prove2.me/theorems/718b815a-13af-590d-a9a5-f20fffdfad45
-- title:
--   Paper: rounded duhamel quarter
-- statement:
--   Section 1, Duhamel display (sec1-43): integrating the rounded error gives `h/4`.
--   Only the stated derivative bound within `[0,1]` is needed; Lipschitz continuity of the
--   path follows from it. Evolutions here use physical time `[0,N]`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/RoundedClockQuarter.lean#L60-L81
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/RoundedClockQuarter.lean#L60-L81

module
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_f5.hex_7d.Def_UnitaryProducts_Prose_RoundedClockQuarter
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Set MeasureTheory Real
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
open UnitStepsProse
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Paper.rounded_duhamel_quarter {H Hd U V : ℝ → 𝕄} {N : ℕ} {h : ℝ}
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    (hbd : ∀ s ∈ Icc (0 : ℝ) 1, ‖Hd s‖ ≤ h)
    (hU : IsEvolution (fun t ↦ H (t / N)) U 0 N)
    (hV : IsEvolution (fun t ↦ H ((⌊t + 1 / 2⌋ : ℝ) / N)) V 0 N) :
    ‖V N - U N‖ ≤ h / 4 := by sorry
