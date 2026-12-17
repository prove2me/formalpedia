-- Prove2me | Theorems.hex_6f.hex_05.Thm_GlobalTheory_LineForm_PLStep_wInt_tendsto
-- name    : GlobalTheory.LineForm.PLStep.wInt_tendsto
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T17:09:38.929717+00:00
-- url     : https://prove2.me/theorems/6f05037c-3a54-5da0-83e2-950336943a4f
-- title:
--   PLStep: w Int tendsto
-- statement:
--   The PLStep construction uses the w Int tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleChernIntegralPullFifth.lean#L52-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleChernIntegralPullFifth.lean#L52-L63

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_13.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFormsCalculusHolomorphicAtlasStatement
import Definitions.hex_ca.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasTopFormIntegralFiniteAdditiveHomogeneousStatement
import Definitions.hex_03.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernFormPropertiesStatement
import Definitions.hex_e8.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernIntegralPullFourthStatement
import Definitions.hex_e4.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSubOfIsFormStatement
import Definitions.hex_61.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleHermitianLineCurvatureStatement
import Definitions.hex_df.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcIntegrationByPartsStatement
import Definitions.hex_4c.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedIntegralOfContinuousStatement
import Definitions.hex_30.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcLogPlusConstantStatement
import Definitions.hex_10.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothCompositionFormStatement
import Definitions.hex_1e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleHermitianLineIntegralStatement
import Definitions.hex_d1.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoFlagsSineSquaredIdentityStatement
import Definitions.hex_f1.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleHermitianLineHeightStatement
import Definitions.hex_90.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleHermitianLineLimitStatement
import Definitions.hex_49.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernIntegralPullFifth
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxForm GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier GlobalTheory.CovTest GlobalTheory.CovTest.SwapLine GlobalTheory.LineForm
open scoped Classical
open GlobalTheory GlobalTheory.LineForm GlobalTheory.LineForm.PLStep
variable {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n)

theorem GlobalTheory.LineForm.PLStep.wInt_tendsto [MeasurableSpace M] (α : A.Fld) {G : ℝ → M → ℝ} {g b : M → ℝ} {l : Filter ℝ}
    [l.IsCountablyGenerated]
    (hm : ∀ᶠ t in l, ∀ ε : ℤˣ, AEStronglyMeasurable (G t) (A.part α ε))
    (hb : ∀ ε : ℤˣ, Integrable b (A.part α ε))
    (hbd : ∀ᶠ t in l, ∀ ε : ℤˣ, ∀ᵐ y ∂A.part α ε, ‖G t y‖ ≤ b y)
    (hl : ∀ ε : ℤˣ, ∀ᵐ y ∂A.part α ε, Tendsto (fun t => G t y) l (𝓝 (g y))) :
    Tendsto (fun t => wInt A (G t) α) l (𝓝 (wInt A g α)) := by sorry
