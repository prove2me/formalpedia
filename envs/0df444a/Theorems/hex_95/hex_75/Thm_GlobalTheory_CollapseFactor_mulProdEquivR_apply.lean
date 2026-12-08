-- Prove2me | Theorems.hex_95.hex_75.Thm_GlobalTheory_CollapseFactor_mulProdEquivR_apply
-- name    : GlobalTheory.CollapseFactor.mulProdEquivR_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T02:16:32.02264+00:00
-- url     : https://prove2.me/theorems/9575ab4b-55ac-5a9f-b518-fbd428ce27d1
-- title:
--   Collapse Factor: mul Prod Equiv R apply
-- statement:
--   The Collapse Factor construction uses the mul Prod Equiv R apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IntegralQuotientEqIntegralFactorQuotient.lean#L68-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IntegralQuotientEqIntegralFactorQuotient.lean#L68-L69

import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HzUnit
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_af.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralQuotientEqIntegralFactorQuotient
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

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
variable {G G₁ G₂ R : Subgroup H} (hc : ∀ a ∈ G₁, ∀ b ∈ G₂, a * b = b * a) (e : (G₁ × G₂) ≃ₜ G)
    (he : ∀ p, (e p : H) = p.1 * p.2)
variable (hRm : ∀ a ∈ G₁, ∀ b ∈ G₂, a * b ∈ R → a ∈ R ∧ b ∈ R)

theorem GlobalTheory.CollapseFactor.mulProdEquivR_apply (p : R.subgroupOf G₁ × R.subgroupOf G₂) :
    (mulProdEquivR hc e he hRm p : G) = mulProdEquiv hc e he (p.1.1, p.2.1) := by sorry
