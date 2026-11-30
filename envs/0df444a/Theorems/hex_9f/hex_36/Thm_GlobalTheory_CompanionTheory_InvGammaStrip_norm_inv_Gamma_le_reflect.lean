-- Prove2me | Theorems.hex_9f.hex_36.Thm_GlobalTheory_CompanionTheory_InvGammaStrip_norm_inv_Gamma_le_reflect
-- name    : GlobalTheory.CompanionTheory.InvGammaStrip.norm_inv_Gamma_le_reflect
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:24:36.483518+00:00
-- url     : https://prove2.me/theorems/9f36da21-d642-5fbd-b734-2ef08cadc503
-- title:
--   Inv Gamma Strip: norm inv Gamma le reflect
-- statement:
--   The Inv Gamma Strip construction uses the norm inv Gamma le reflect property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormInvGammaLeReflect.lean#L10-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormInvGammaLeReflect.lean#L10-L34

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_LGrowthGamma
import Definitions.hex_f1.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DigammaBoundVerticalStrip
import Definitions.hex_c2.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormInvGammaLeReflect
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Set
open scoped Real
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InvGammaStrip

theorem GlobalTheory.CompanionTheory.InvGammaStrip.norm_inv_Gamma_le_reflect {z : ℂ} (hre : z.re < 1) (him : z.im ≠ 0) :
    ‖(Complex.Gamma z)⁻¹‖ ≤ Real.Gamma (1 - z.re) * Real.exp (π * |z.im|) / π := by sorry
