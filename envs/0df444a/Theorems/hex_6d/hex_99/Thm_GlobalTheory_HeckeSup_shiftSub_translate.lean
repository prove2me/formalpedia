-- Prove2me | Theorems.hex_6d.hex_99.Thm_GlobalTheory_HeckeSup_shiftSub_translate
-- name    : GlobalTheory.HeckeSup.shiftSub_translate
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:48:53.520313+00:00
-- url     : https://prove2.me/theorems/6d99f9c2-75fe-5c85-8da1-62796f87ade1
-- title:
--   Hecke Sup: shift Sub translate
-- statement:
--   The Hecke Sup construction uses the shift Sub translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ShiftSubTranslate.lean#L55-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ShiftSubTranslate.lean#L55-L66

import Mathlib
import Definitions.hex_af.hex_a4.Def_Formalism_LocalToGlobal_ProjectiveLattices_SpMapAlgHomId
import Definitions.hex_b0.hex_04.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaTranslateRangeGap
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkAd
import Definitions.hex_b2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointIntertwines
import Definitions.hex_66.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultValueLeftContLevel
import Definitions.hex_69.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ShiftSubTranslate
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
open NumberField IsDedekindDomain
open scoped TensorProduct
open GlobalTheory GlobalTheory.HeckeSup
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
  Formalism.IndefR.FWT Formalism.L2.Pj Formalism.IndefR.Lev ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {Γ G : Type} [Group Γ] [Group G] (L : G → Γ → Prop) (u : Γ → ℂ)
variable {L u}

theorem GlobalTheory.HeckeSup.shiftSub_translate (hmul : ∀ g g' k k', L g k → L g' k' → L (g * g') (k * k')) {c : ℂ} {z : G}
    (hz : z ∈ Subgroup.center G) {k₀ : Γ} (h₀ : L z k₀) {Φ : Γ → ℂ} (hΦ : Φ ∈ shiftSub L u c k₀) {g : G} {k : Γ}
    (hk : L g k) : (fun h => Φ (h * k)) ∈ shiftSub L u c k₀ := by sorry
