-- Prove2me | Theorems.hex_7d.hex_ad.Thm_GlobalTheory_BetaInv_ddc_inv
-- name    : GlobalTheory.BetaInv.ddc_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T00:59:55.018481+00:00
-- url     : https://prove2.me/theorems/7daddf4e-c9b5-53f5-8720-990b01c1293e
-- title:
--   Beta Inv: ddc inv
-- statement:
--   The Beta Inv construction uses the ddc inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SecondDerivComp.lean#L95-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SecondDerivComp.lean#L95-L116

import Mathlib
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_f7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenAndFderivMoebI
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_57.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SecondDerivComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField MeasureTheory Formalism.DegreeFormula Formalism.MJ Formalism.UG Formalism.L2.Geo
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ENNReal ContDiff Topology
open GlobalTheory GlobalTheory.BetaInv
variable {ι : Type} [Fintype ι] {p q : ℕ}

theorem GlobalTheory.BetaInv.ddc_inv {f : Pt ι p q → ℝ} (hf : SmoothOn fun z => (f z : ℂ)) {g : ι → GL (Fin p ⊕ Fin q) ℂ}
    (hg : g ∈ UpqI ι p q) (hinv : ∀ z ∈ DomI ι p q, f (moebI g z) = f z) {z : Pt ι p q} (hz : z ∈ DomI ι p q)
    (ξ : Pt ι p q) : ddc f (moebI g z) (fun τ => tanAct (g τ) (z τ) (ξ τ)) = ddc f z ξ := by sorry
