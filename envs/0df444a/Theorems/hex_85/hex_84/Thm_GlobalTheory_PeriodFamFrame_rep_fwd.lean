-- Prove2me | Theorems.hex_85.hex_84.Thm_GlobalTheory_PeriodFamFrame_rep_fwd
-- name    : GlobalTheory.PeriodFamFrame.rep_fwd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:28:07.421665+00:00
-- url     : https://prove2.me/theorems/85845484-0795-5e9c-8f9e-b2f25400d790
-- title:
--   Period Fam Frame: rep fwd
-- statement:
--   The Period Fam Frame construction uses the rep fwd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsAnalyticFrameFamilyOfHolomorphicPeriodMaps.lean#L169-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsAnalyticFrameFamilyOfHolomorphicPeriodMaps.lean#L169-L208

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.PeriodFamFrame.rep_fwd (X : Data E r) {La : Type} [AddCommGroup La] [Module (𝓞 E) La] (φ : La ≃ₗ[𝓞 E] X.Λ) {g : ℕ}
    (ty : Fin g → (E →+* ℂ)) (idx : Fin g → ℕ) (hidx : ∀ j, ty j ∉ X.Ψ → idx j < X.p0) (x' : Frame X.Ψ r)
    (h : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)) (Q : La → Fin g → ℂ)
    (hQ : ∀ (a : 𝓞 E) v j, Q (a • v) j = ty j (a : E) * Q v j)
    (hh : ∀ v, Q v = h (fun j => Formalism.L2.PjFree.perFr X x' (φ v : Fin r → E) (ty j) (idx j)))
    (ρ : X.Ψ) (j : Fin g) (hj : ty j = conjEmb ρ.1) :
    ∃ w : Fin r → ℂ, (∀ k : Fin r, X.p0 ≤ (k : ℕ) → w k = 0) ∧
      ∀ v, Q v j = hermC ρ.1 X.Gm (mat x' ρ *ᵥ w) (Data.emb ρ.1 (φ v : Fin r → E)) := by sorry
