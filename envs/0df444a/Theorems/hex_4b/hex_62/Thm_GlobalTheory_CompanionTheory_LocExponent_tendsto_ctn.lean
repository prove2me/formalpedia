-- Prove2me | Theorems.hex_4b.hex_62.Thm_GlobalTheory_CompanionTheory_LocExponent_tendsto_ctn
-- name    : GlobalTheory.CompanionTheory.LocExponent.tendsto_ctn
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T19:47:53.235169+00:00
-- url     : https://prove2.me/theorems/4b62537e-3820-573b-8a17-919fbd9c2dae
-- title:
--   Loc Exponent: tendsto ctn
-- statement:
--   The Loc Exponent construction uses the tendsto ctn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TendstoExpMulPoly.lean#L148-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TendstoExpMulPoly.lean#L148-L163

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}

theorem GlobalTheory.CompanionTheory.LocExponent.tendsto_ctn (hSize : SizeT) {φ : GA E N → ℂ} (hφ : Continuous φ) (hLoc : Loc φ) {r : ℕ}
    (hr : 0 < r) (hrN : r < N) (μ : Measure (GA E N)) [hμ : μ.IsHaarMeasure] {ε : ℝ} (hε : 0 < ε)
    {Q : Set (GA E N)} (hQ : IsCompact Q) :
    Tendsto (fun t : ℝ => Real.exp (-(2 * (An.rho E N r + ε) * t)) *
      ∫ g in Q, ‖An.ctn r φ (An.aR E N r t * g)‖ ^ 2 ∂μ) atTop (𝓝 0) := by sorry
