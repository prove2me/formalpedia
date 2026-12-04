-- Prove2me | Theorems.hex_7f.hex_89.Thm_GlobalTheory_HeckeSup_shift_eq
-- name    : GlobalTheory.HeckeSup.shift_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:48:53.532276+00:00
-- url     : https://prove2.me/theorems/7f89dc0d-3e27-5252-8e74-b08c9d5a25a9
-- title:
--   Hecke Sup: shift eq
-- statement:
--   The Hecke Sup construction uses the shift eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ShiftSubTranslate.lean#L69-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ShiftSubTranslate.lean#L69-L78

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
omit [Group G]

theorem GlobalTheory.HeckeSup.shift_eq {n : ℕ} {θ : Γ → ℂ} {a : Fin n → ℂ} {p pE : Fin n → Γ → ℂ} {k g : Γ} {c ph : ℂ} (hph : ph ≠ 0)
    (e1 : θ = ∑ j, a j • p j) (hr : ∀ j h, pE j h = u h * p j h) (hu : u (g * k) * θ (g * k) = u g * θ (g * k))
    (e3 : ph * θ g = c * ∑ j, a j * pE j (g * k)) : θ g = c / ph * u g * θ (g * k) := by sorry
