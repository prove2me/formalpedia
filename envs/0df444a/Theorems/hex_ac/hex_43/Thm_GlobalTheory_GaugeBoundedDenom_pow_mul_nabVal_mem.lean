-- Prove2me | Theorems.hex_ac.hex_43.Thm_GlobalTheory_GaugeBoundedDenom_pow_mul_nabVal_mem
-- name    : GlobalTheory.GaugeBoundedDenom.pow_mul_nabVal_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:57:36.931909+00:00
-- url     : https://prove2.me/theorems/ac43ebc7-d762-58ca-88f4-85fc2766f9e8
-- title:
--   Gauge Bounded Denom: pow mul nab Val mem
-- statement:
--   The Gauge Bounded Denom construction uses the pow mul nab Val mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCanonGaugeNabValBoundedDenom.lean#L165-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCanonGaugeNabValBoundedDenom.lean#L165-L237

import Mathlib
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_55.hex_6e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_SigCancel
import Definitions.hex_d9.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CanonGaugeDmonOfHLIntegral
import Definitions.hex_6d.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BilinPartCanonGaugeCongr
import Definitions.hex_10.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsSymmBalancedCongrOfSeparability
import Definitions.hex_51.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsSepDiscr
import Definitions.hex_e8.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BilinearLogFormEvalZeroRightEqZero
import Definitions.hex_cd.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCanonGaugeNabValBoundedDenom
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open MvPowerSeries NumberField TensorProduct Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open GlobalTheory.QuadDeriv GlobalTheory.GaugeInt
open GlobalTheory GlobalTheory.GaugeBoundedDenom

theorem GlobalTheory.GaugeBoundedDenom.pow_mul_nabVal_mem {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O] (k : Type)
    [CommRing k] [Algebra ℚ k] [Algebra R k] (B : FB R d O) (g : PS k 2 d) (hg : B.IsCanonGauge k g) (δ : k)
    (hδ : δ ∈ (algebraMap R k).range) (hβ : ∀ i j, δ * bilinPart k g i j ∈ (algebraMap R k).range)
    (w0 : O) (m : ℕ) (f : PS R 1 d) (ι : Type) [Fintype ι] (u : ι → Fin d → R) (α : ι →₀ ℕ) :
    δ ^ α.degree * B.nabVal k g w0 m (FB.toK k f) (fun l i => algebraMap R k (u l i))
      (MvPolynomial.monomial α 1) ∈ (algebraMap R k).range := by sorry
