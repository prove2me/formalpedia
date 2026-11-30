-- Prove2me | Theorems.hex_a0.hex_26.Thm_P2M_GlobalTheory_T_fg_inf_sup_of_isCompl__cc7428ca342a
-- name    : P2M_GlobalTheory_T_fg_inf_sup_of_isCompl__cc7428ca342a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:51:36.824776+00:00
-- url     : https://prove2.me/theorems/a026e34d-80f6-4c0c-9f7e-8800749e356c
-- title:
--   P2 M Global Theory T fg inf sup of is Compl  cc7428ca342a: P2 M Global Theory T fg inf sup of is Compl  cc7428ca342a
-- statement:
--   The P2 M Global Theory T fg inf sup of is Compl  cc7428ca342a construction uses the P2 M Global Theory T fg inf sup of is Compl  cc7428ca342a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FgInfSupOfIsComplStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FgInfSupOfIsComplStatement.lean#L6-L7

import Mathlib
import Definitions.hex_26.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FgInfSupOfIsCompl
import Mathlib
import Definitions.hex_94.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FgInfSupOfIsComplStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_fg_inf_sup_of_isCompl__cc7428ca342a : ∀ (K V : Type) [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (A : Submodule (𝓞 K) V) (U U' : Submodule K V), A.FG → IsCompl U U' → (U.restrictScalars (𝓞 K) ⊓ (A ⊔ U'.restrictScalars (𝓞 K))).FG := by sorry

alias «GlobalTheory».«T».«fg_inf_sup_of_isCompl'» := P2M_GlobalTheory_T_fg_inf_sup_of_isCompl__cc7428ca342a
