-- Prove2me | Theorems.hex_b3.hex_46.Thm_Formalism_QuantumDeterminants_ioh_qminor_fun
-- name    : Formalism.QuantumDeterminants.ioh_qminor_fun
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T16:58:10.056293+00:00
-- url     : https://prove2.me/theorems/b346cfd7-9508-4252-8020-da4fde640cbe
-- title:
--   Quantum Determinants: ioh qminor fun
-- statement:
--   The Quantum Determinants construction uses the ioh qminor fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FormalDegreeBessel/FormalDegreeRatio/CapelliHighestWeightConjugated.lean#L300-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FormalDegreeBessel/FormalDegreeRatio/CapelliHighestWeightConjugated.lean#L300-L306

import Definitions.hex_17.hex_d7.Def_Formalism_FormalDegreeBessel_StatementIO
import Definitions.hex_9a.hex_e4.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_IOCentral
import Definitions.hex_d2.hex_e5.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_IOLeft
import Definitions.hex_52.hex_b1.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_CapelliHighestWeightConjugated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ContDiff
noncomputable section
open Formalism Formalism.QuantumDeterminants
open Formalism.REAL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.QuantumDeterminants.ioh_qminor_fun (ε : Fin n → Bool) (H P Q : Matrix (Fin n) (Fin n) ℂ) (hQP : Q * P = 1)
    (hPQ : P * Q = 1) (hH : H = Pᴴ * Jm ε * P) {t : ℕ} (α β : Fin t → Fin n) (u : ℂ)
    (G : Matrix (Fin n) (Fin n) ℂ → E) :
    (fun y => qminorOp (EabH H) α β u G (Q * y * P)) =
      qminorOp (fun a b => EcV ε (P * Matrix.single a b 1 * Q)) α β u (fun y => G (Q * y * P)) := by sorry
