-- Prove2me | Theorems.hex_4a.hex_8c.Thm_Formalism_QuantumDeterminants_WRPres_wirtBar_contDiffOn
-- name    : Formalism.QuantumDeterminants.WRPres.wirtBar_contDiffOn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T10:19:21.72256+00:00
-- url     : https://prove2.me/theorems/4a8cc86a-17de-42c0-876f-6635aee7c72c
-- title:
--   WRPres: wirt Bar cont Diff On
-- statement:
--   The WRPres construction uses the wirt Bar cont Diff On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FormalDegreeBessel/FormalDegreeRatio/WRPres.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FormalDegreeBessel/FormalDegreeRatio/WRPres.lean#L34-L39

import Definitions.hex_6a.hex_69.Def_Formalism_FormalDegreeBessel_StatementWR
import Definitions.hex_2e.hex_81.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRPres
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff
noncomputable section
open Formalism Formalism.QuantumDeterminants
open Formalism.QuantumDeterminants.WRPres
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.QuantumDeterminants.WRPres.wirtBar_contDiffOn {f : (Fin m → ℂ) → E} (hf : ContDiffOn ℝ ∞ f (OmX m)) (l : Fin m) :
    ContDiffOn ℝ ∞ (wirtBar l f) (OmX m) := by sorry
