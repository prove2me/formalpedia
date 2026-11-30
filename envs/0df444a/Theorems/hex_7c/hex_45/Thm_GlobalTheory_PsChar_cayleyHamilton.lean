-- Prove2me | Theorems.hex_7c.hex_45.Thm_GlobalTheory_PsChar_cayleyHamilton
-- name    : GlobalTheory.PsChar.cayleyHamilton
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:31:05.499093+00:00
-- url     : https://prove2.me/theorems/7c45a829-a6f3-5e84-a35f-4628373ec9fd
-- title:
--   Ps Char: cayley Hamilton
-- statement:
--   The Ps Char construction uses the cayley Hamilton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CayleyHamilton.lean#L164-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CayleyHamilton.lean#L164-L240

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_ae.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPsCharOne
import Definitions.hex_5b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CayleyHamilton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N GlobalTheory.PsChar
open GlobalTheory GlobalTheory.PsChar
open Polynomial
open Polynomial

theorem GlobalTheory.PsChar.cayleyHamilton (k R : Type) [Field k] [CharZero k] [Ring R] [Algebra k R]
    (d : ℕ) (T : R →ₗ[k] k) (h : _root_.GlobalTheory.PsChar.IsPsChar d (fun x => T x)) (x : R) :
    ∃ p : Polynomial k, p.Monic ∧ p.natDegree = d ∧ ∀ y : R, T (Polynomial.aeval x p * y) = 0 := by sorry
