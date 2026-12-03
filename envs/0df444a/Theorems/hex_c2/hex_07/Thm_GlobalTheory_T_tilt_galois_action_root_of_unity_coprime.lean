-- Prove2me | Theorems.hex_c2.hex_07.Thm_GlobalTheory_T_tilt_galois_action_root_of_unity_coprime
-- name    : GlobalTheory.T.tilt_galois_action_root_of_unity_coprime
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:21:51.641173+00:00
-- url     : https://prove2.me/theorems/c2078a40-6b6c-5a81-ac3a-20c60828de40
-- title:
--   T: tilt galois action root of unity coprime
-- statement:
--   The T construction uses the tilt galois action root of unity coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TiltGaloisActionRootOfUnityCoprimeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TiltGaloisActionRootOfUnityCoprimeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_77.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltGaloisActionRootOfUnityCoprime
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_93.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltGaloisActionRootOfUnityCoprimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tilt_galois_action_root_of_unity_coprime : ∀ (l : ℕ) [Fact l.Prime] (e : Per.Fl l) (m n : ℕ) (g : GQ l), 0 < m → ¬ l ∣ m → e ^ m = 1 → (∀ x : Om l, x ^ m = 1 → g x = x ^ n) → Per.σF g e = e ^ n := by sorry
