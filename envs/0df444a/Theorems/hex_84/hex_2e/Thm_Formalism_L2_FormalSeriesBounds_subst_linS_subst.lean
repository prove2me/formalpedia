-- Prove2me | Theorems.hex_84.hex_2e.Thm_Formalism_L2_FormalSeriesBounds_subst_linS_subst
-- name    : Formalism.L2.FormalSeriesBounds.subst_linS_subst
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T04:26:50.723826+00:00
-- url     : https://prove2.me/theorems/842e655a-55ab-42c2-91fd-5a7b471d0b13
-- title:
--   Formal Series Bounds: subst lin S subst
-- statement:
--   The Formal Series Bounds construction uses the subst lin S subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/LemmaMLin.lean#L253-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/LemmaMLin.lean#L253-L256

import Definitions.hex_46.hex_01.Def_Formalism_LocalToGlobal_CharacterGerms_LatticeInclusionFormsInjective
import Definitions.hex_df.hex_df.Def_Formalism_FrobeniusBaseCase_BaseCaseFalseGeneral
import Definitions.hex_ea.hex_fe.Def_Formalism_LocalToGlobal_CharacterGerms_LemmaMLin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open MvPowerSeries
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.BaseCaseIdentities (OrdGE NoConst)
variable {C : Type*} [Field C] {σ τ : Type*} [Fintype τ]

theorem Formalism.L2.FormalSeriesBounds.subst_linS_subst [Finite σ] {ρ : Type*} [Finite ρ] (M : τ → σ → C)
    {a : ρ → MvPowerSeries σ C} (ha : ∀ s, constantCoeff (a s) = 0) (γ : MvPowerSeries ρ C) :
    subst (linS M) (subst a γ) = subst (fun s => subst (linS M) (a s)) γ := by sorry
