-- Prove2me | Theorems.hex_ba.hex_b5.Thm_GlobalTheory_CompanionTheory_QuotProduct_lintegral_prod_subgroup
-- name    : GlobalTheory.CompanionTheory.QuotProduct.lintegral_prod_subgroup
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:59:41.855052+00:00
-- url     : https://prove2.me/theorems/bab566af-b04e-5442-ac98-e9308f2df4be
-- title:
--   Quot Product: lintegral prod subgroup
-- statement:
--   The Quot Product construction uses the lintegral prod subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralProdSubgroup.lean#L24-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralProdSubgroup.lean#L24-L32

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_a1.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralNonnegNormaliserEq
import Definitions.hex_d0.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralProdSubgroup
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
open PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuotProduct
variable {G₁ G₂ : Type} [Group G₁] [Group G₂] [MeasurableSpace G₁] [MeasurableSpace G₂]
  [MeasurableMul₂ G₁] [MeasurableMul₂ G₂] {T₁ : Subgroup G₁} {T₂ : Subgroup G₂}
  {ν₁ : Measure T₁} [SFinite ν₁] {ν₂ : Measure T₂} [SFinite ν₂] {ν : Measure (T₁.prod T₂)}

theorem GlobalTheory.CompanionTheory.QuotProduct.lintegral_prod_subgroup (hν : ν.map split = ν₁.prod ν₂) {ρ : G₁ × G₂ → ℝ≥0∞}
    (hρ : Measurable ρ) (g : G₁ × G₂) :
    ∫⁻ h : T₁.prod T₂, ρ ((h : G₁ × G₂) * g) ∂ν =
      ∫⁻ t₁ : T₁, ∫⁻ t₂ : T₂, ρ ((t₁ : G₁) * g.1, (t₂ : G₂) * g.2) ∂ν₂ ∂ν₁ := by sorry
