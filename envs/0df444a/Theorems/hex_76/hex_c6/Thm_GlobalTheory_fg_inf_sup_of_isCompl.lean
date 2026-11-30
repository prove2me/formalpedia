-- Prove2me | Theorems.hex_76.hex_c6.Thm_GlobalTheory_fg_inf_sup_of_isCompl
-- name    : GlobalTheory.fg_inf_sup_of_isCompl
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:57:21.321927+00:00
-- url     : https://prove2.me/theorems/76c6cc07-b96a-46cb-bbbd-f681ef7a5199
-- title:
--   Global Theory: fg inf sup of is Compl
-- statement:
--   The Global Theory construction uses the fg inf sup of is Compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FgInfSupOfIsCompl.lean#L6-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FgInfSupOfIsCompl.lean#L6-L41

import Mathlib
import Definitions.hex_26.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FgInfSupOfIsCompl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory

theorem GlobalTheory.fg_inf_sup_of_isCompl (K V : Type) [Field K] [NumberField K] [AddCommGroup V] [Module K V]
    [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (A : Submodule (𝓞 K) V) (U U' : Submodule K V) :
    A.FG → IsCompl U U' →
      (U.restrictScalars (𝓞 K) ⊓ (A ⊔ U'.restrictScalars (𝓞 K))).FG := by sorry
