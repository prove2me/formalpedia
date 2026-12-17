-- Prove2me | Theorems.hex_4c.hex_e3.Thm_GlobalTheory_PeriodFamFrame_sep_types
-- name    : GlobalTheory.PeriodFamFrame.sep_types
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:56:25.500481+00:00
-- url     : https://prove2.me/theorems/4ce33401-fc59-5dec-bf16-aa643c406a0e
-- title:
--   Period Fam Frame: sep types
-- statement:
--   The Period Fam Frame construction uses the sep types property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsAnalyticFrameFamilyOfHolomorphicPeriodMaps.lean#L18-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsAnalyticFrameFamilyOfHolomorphicPeriodMaps.lean#L18-L66

import Mathlib
import Definitions.hex_e0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultOfNotMem
import Definitions.hex_7f.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricUniformisationSmoothOnInterior
import Definitions.hex_d7.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtEqOfPtOfFrameEq
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_ad.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_LminorSubmatrixCastSucc
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_70.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_UnitHmD
import Definitions.hex_4b.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAnalyticFrameFamilyOfHolomorphicPeriodMaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame
open GlobalTheory.PointChern Filter Topology
open scoped Matrix
open GlobalTheory GlobalTheory.PeriodFamFrame
open ReciprocityTheory.ChartRestriction.G.FD

theorem GlobalTheory.PeriodFamFrame.sep_types {E : Type} [Field E] [NumberField E] {La : Type} [AddCommGroup La] [Module (𝓞 E) La]
    {g : ℕ} (ty : Fin g → (E →+* ℂ)) (G : Fin g → La → ℂ) (τ : E →+* ℂ) (c : Fin g → ℂ) (F : La → ℂ)
    (hG : ∀ j (a : 𝓞 E) v, G j (a • v) = ty j (a : E) * G j v)
    (hF : ∀ (a : 𝓞 E) v, F (a • v) = τ (a : E) * F v)
    (hsum : ∀ v, F v = ∑ j, c j * G j v) :
    ∀ v, F v = ∑ j, (if ty j = τ then c j else 0) * G j v := by sorry
