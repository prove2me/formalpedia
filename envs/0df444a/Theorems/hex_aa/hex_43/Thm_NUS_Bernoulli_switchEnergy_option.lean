-- Prove2me | Theorems.hex_aa.hex_43.Thm_NUS_Bernoulli_switchEnergy_option
-- name    : NUS.Bernoulli.switchEnergy_option
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:50:51.535084+00:00
-- url     : https://prove2.me/theorems/aa437a3a-b8ed-489b-b916-3ef997b38447
-- title:
--   Bernoulli: switch Energy option
-- statement:
--   The coordinate switch-off energy also splits at the distinguished `Option`
--   coordinate.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L479-L515
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L479-L515

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem NUS.Bernoulli.switchEnergy_option {i : Type*} [Fintype i] [DecidableEq i] [DecidableEq (Option i)]
    (θ : ℝ) (F : (Option i → Bool) → ℝ) :
    expect θ (fun ω => ∑ t, (F ω - F (Function.update ω t false)) ^ 2) =
      θ * expect θ (fun a : i → Bool =>
        (F (optionOutcome true a) - F (optionOutcome false a)) ^ 2)
      + θ * expect θ (fun a : i → Bool => ∑ t,
        (F (optionOutcome true a) -
          F (optionOutcome true (Function.update a t false))) ^ 2)
      + (1 - θ) * expect θ (fun a : i → Bool => ∑ t,
        (F (optionOutcome false a) -
          F (optionOutcome false (Function.update a t false))) ^ 2) := by sorry
