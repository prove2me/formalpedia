-- Prove2me | Theorems.hex_9b.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhModel_permExp_eq_iff
-- name    : GlobalTheory.CompanionTheory.Ar.Top.HhModel.permExp_eq_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:34:51.396765+00:00
-- url     : https://prove2.me/theorems/9b035b03-b593-5811-9941-07ba53848637
-- title:
--   Hh Model: perm Exp eq iff
-- statement:
--   The Hh Model construction uses the perm Exp eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/DivisibilityTowers/LowerBoundOfBaseSetting.lean#L31-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/DivisibilityTowers/LowerBoundOfBaseSetting.lean#L31-L43

import Mathlib
import Definitions.hex_a1.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HasBaseDegreeSetting
import Definitions.hex_be.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LowerBoundOfBaseSetting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.HhModel
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Top.HhModel.permExp_eq_iff (σ : Unit → Equiv.Perm (Fin 2)) :
    Finsupp.single ((), (1 : Fin 2)) 1 = permExp σ ↔ σ () = Equiv.swap 0 1 := by sorry
