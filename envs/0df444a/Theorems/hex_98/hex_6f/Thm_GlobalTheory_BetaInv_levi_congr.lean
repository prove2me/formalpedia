-- Prove2me | Theorems.hex_98.hex_6f.Thm_GlobalTheory_BetaInv_levi_congr
-- name    : GlobalTheory.BetaInv.levi_congr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T01:00:15.736028+00:00
-- url     : https://prove2.me/theorems/986f03e6-a691-53ce-accf-a42eddd64c59
-- title:
--   Beta Inv: levi congr
-- statement:
--   The Beta Inv construction uses the levi congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SecondDerivComp.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SecondDerivComp.lean#L24-L28

import Mathlib
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_f7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenAndFderivMoebI
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_57.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SecondDerivComp
import Theorems.hex_d8.hex_5a.Thm_GlobalTheory_LiftsToSymplectic_levi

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
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
omit [CompleteSpace W]

theorem GlobalTheory.BetaInv.levi_congr {F G : W → ℂ} {x : W} (h : F =ᶠ[𝓝 x] G) (u : W) : levi F x u = levi G x u := by sorry
