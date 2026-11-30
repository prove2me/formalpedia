-- Prove2me | Theorems.hex_c4.hex_77.Thm_GlobalTheory_matAct_comp_linear
-- name    : GlobalTheory.matAct_comp_linear
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:49:15.639364+00:00
-- url     : https://prove2.me/theorems/c477b00d-1254-5a3b-8cd1-837d5ca6df96
-- title:
--   Global Theory: mat Act comp linear
-- statement:
--   The Global Theory construction uses the mat Act comp linear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthKerMatActKmodEqAddValDet.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthKerMatActKmodEqAddValDet.lean#L9-L13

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

theorem GlobalTheory.matAct_comp_linear {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (f : M →ₗ[R] N)
    (v : Fin n → M) : matAct (M := N) A (fun i => f (v i)) = fun i => f (matAct (M := M) A v i) := by sorry
