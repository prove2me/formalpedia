-- Prove2me | Theorems.hex_7a.hex_4d.Thm_GlobalTheory_length_ker_matAct_eq_top
-- name    : GlobalTheory.length_ker_matAct_eq_top
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:39:37.338659+00:00
-- url     : https://prove2.me/theorems/7a4da5fd-2294-50bd-bcdf-e90612f47e3d
-- title:
--   Global Theory: length ker mat Act eq top
-- statement:
--   The Global Theory construction uses the length ker mat Act eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthKerMatActKmodEqAddValDet.lean#L110-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthKerMatActKmodEqAddValDet.lean#L110-L169

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_2f.hex_49.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthKerMatActKmodEqAddValDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Formalism.MainNotions.BlochKatoReduction Formalism.BasicNotions

theorem GlobalTheory.length_ker_matAct_eq_top {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) O) (h : A.det = 0) :
    Module.length O (LinearMap.ker (matAct (M := KmodO O) A)) = ⊤ := by sorry
