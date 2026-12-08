-- Prove2me | Theorems.hex_7c.hex_45.Thm_GlobalTheory_CollapseFactor_f_mul_eq_zero
-- name    : GlobalTheory.CollapseFactor.f_mul_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T02:15:08.784945+00:00
-- url     : https://prove2.me/theorems/7c451e43-4370-508e-9043-606b40ac36d5
-- title:
--   Collapse Factor: f mul eq zero
-- statement:
--   The Collapse Factor construction uses the f mul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IntegralQuotientEqIntegralFactorQuotient.lean#L84-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IntegralQuotientEqIntegralFactorQuotient.lean#L84-L102

import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HzUnit
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_af.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralQuotientEqIntegralFactorQuotient
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CollapseFactor
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {G G₁ G₂ R K₂ : Subgroup H} {f : H → ℂ}

theorem GlobalTheory.CollapseFactor.f_mul_eq_zero (hc : ∀ a ∈ G₁, ∀ b ∈ G₂, a * b = b * a) (e : (G₁ × G₂) ≃ₜ G)
    (he : ∀ p, (e p : H) = p.1 * p.2) (hRm : ∀ a ∈ G₁, ∀ b ∈ G₂, a * b ∈ R → a ∈ R ∧ b ∈ R)
    (h1 : G₁ ≤ G) (h2 : G₂ ≤ G) (hK₂ : K₂ ≤ G₂)
    (hf3 : ∀ g ∈ G, f g ≠ 0 → ∃ r ∈ R, r ∈ G ∧ ∃ x ∈ G₁, ∃ k ∈ K₂, g = r * x * k)
    {x y : H} (hx : x ∈ G₁) (hy : y ∈ G₂) (hno : ∀ b ∈ R, b ∈ G₂ → b * y ∉ K₂) : f (x * y) = 0 := by sorry
