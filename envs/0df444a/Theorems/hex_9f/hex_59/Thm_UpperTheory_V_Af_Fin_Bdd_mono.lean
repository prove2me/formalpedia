-- Prove2me | Theorems.hex_9f.hex_59.Thm_UpperTheory_V_Af_Fin_Bdd_mono
-- name    : UpperTheory.V.Af.Fin.Bdd.mono
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T22:01:25.667168+00:00
-- url     : https://prove2.me/theorems/9f59b682-21f3-5635-a61a-580f03c5b629
-- title:
--   Bdd: mono
-- statement:
--   The Bdd construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/FormsFiniteness/FormsFiniteAlt.lean#L39-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/FormsFiniteness/FormsFiniteAlt.lean#L39-L44

import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_ba.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FormsFiniteness_FormsFiniteAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open UpperTheory UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Fin
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem UpperTheory.V.Af.Fin.Bdd.mono {S S' : Submodule ℂ (archSmooth K n)} (h : Bdd S) (hS : S' ≤ S) : Bdd S' := by sorry
