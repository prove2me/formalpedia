-- Prove2me | Theorems.hex_bd.hex_b0.Thm_GlobalTheory_PeriodFamFrame_exists_fam
-- name    : GlobalTheory.PeriodFamFrame.exists_fam
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:36:29.915993+00:00
-- url     : https://prove2.me/theorems/bdb01214-b7cf-573f-aa19-8a983ea2ea0a
-- title:
--   Period Fam Frame: exists fam
-- statement:
--   The Period Fam Frame construction uses the exists fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsAnalyticFrameFamilyOfHolomorphicPeriodMaps.lean#L68-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsAnalyticFrameFamilyOfHolomorphicPeriodMaps.lean#L68-L116

import Mathlib
import Definitions.hex_e0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultOfNotMem
import Definitions.hex_7f.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricUniformisationSmoothOnInterior
import Definitions.hex_d7.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtEqOfPtOfFrameEq
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_ad.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_LminorSubmatrixCastSucc
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_70.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_UnitHmD
import Definitions.hex_4b.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAnalyticFrameFamilyOfHolomorphicPeriodMaps
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_60.hex_bb.Thm_GlobalTheory_UT_SmallPoint_exists_fam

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

theorem GlobalTheory.PeriodFamFrame.exists_fam {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
    {La : Type} [AddCommGroup La] [Module (𝓞 E) La] (φ : La ≃ₗ[𝓞 E] X.Λ) :
    ∃ (n : ℕ) (a : Fin n → La), ∀ ρ : E →+* ℂ, ∃ L : (Fin n → ℂ) →ₗ[ℂ] (Fin r → ℂ),
      ∀ u : Fin r → ℂ, L (fun k => hermC ρ X.Gm u (Data.emb ρ (φ (a k) : Fin r → E))) = u := by sorry
