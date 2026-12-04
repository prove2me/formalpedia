-- Prove2me | Theorems.hex_68.hex_f0.Thm_GlobalTheory_GaugeBoundedDenom_exists_canonGauge_nabVal_bounded_denom
-- name    : GlobalTheory.GaugeBoundedDenom.exists_canonGauge_nabVal_bounded_denom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:57:28.343477+00:00
-- url     : https://prove2.me/theorems/68f005da-2533-5f35-be0b-92c6ea636521
-- title:
--   Gauge Bounded Denom: exists canon Gauge nab Val bounded denom
-- statement:
--   The Gauge Bounded Denom construction uses the exists canon Gauge nab Val bounded denom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCanonGaugeNabValBoundedDenom.lean#L239-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCanonGaugeNabValBoundedDenom.lean#L239-L255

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

theorem GlobalTheory.GaugeBoundedDenom.exists_canonGauge_nabVal_bounded_denom :
    ∀ (V k : Type) [CommRing V] [CommRing k] [Algebra ℚ k] [Algebra V k] (E : Type) [Field E] [NumberField E] [StarRing (𝓞 E)] (d : ℕ) (B : FB V d (𝓞 E)) (h : PS k 2 d), B.IsCanonGauge k h → ∃ h' : PS k 2 d, B.IsCanonGauge k h' ∧ ∀ (w0 : 𝓞 E) (m : ℕ) (f : PS V 1 d) (ι : Type) [Fintype ι] (u : ι → Fin d → V) (α : ι →₀ ℕ), ((2 * NumberField.discr E : ℤ) : k) ^ α.degree * B.nabVal k h' w0 m (FB.toK k f) (fun l i => algebraMap V k (u l i)) (MvPolynomial.monomial α 1) ∈ (algebraMap V k).range := by sorry
