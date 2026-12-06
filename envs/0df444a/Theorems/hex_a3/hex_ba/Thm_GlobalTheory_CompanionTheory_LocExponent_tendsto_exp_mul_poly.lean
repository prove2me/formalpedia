-- Prove2me | Theorems.hex_a3.hex_ba.Thm_GlobalTheory_CompanionTheory_LocExponent_tendsto_exp_mul_poly
-- name    : GlobalTheory.CompanionTheory.LocExponent.tendsto_exp_mul_poly
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T19:48:13.734482+00:00
-- url     : https://prove2.me/theorems/a3baf0c8-58c2-50bb-ad4b-c07288a0f229
-- title:
--   Loc Exponent: tendsto exp mul poly
-- statement:
--   The Loc Exponent construction uses the tendsto exp mul poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TendstoExpMulPoly.lean#L16-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TendstoExpMulPoly.lean#L16-L30

import Mathlib
import Definitions.hex_83.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_InterpolationL2Bound
import Definitions.hex_4c.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_NormalisedExistence_ExistsNormed
import Definitions.hex_59.hex_3b.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExponentialGluing_ExpNegGlueHolds
import Definitions.hex_d2.hex_b3.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2Gluing_IntegralLeToReal
import Definitions.hex_9f.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_UnipotentVanishing_InfAtUnipInvEqZero
import Definitions.hex_47.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TendstoExpMulPoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter Topology
open scoped ENNReal
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E.E3
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocExponent

theorem GlobalTheory.CompanionTheory.LocExponent.tendsto_exp_mul_poly (B ε : ℝ) (hB : 0 ≤ B) (hε : 0 < ε) (M : ℕ) :
    Tendsto (fun t : ℝ => Real.exp (-(2 * ε * t)) * (1 + B * (1 + t)) ^ M) atTop (𝓝 0) := by sorry
