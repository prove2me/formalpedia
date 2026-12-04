-- Prove2me | Theorems.hex_90.hex_65.Thm_GlobalTheory_T_quasiLog_reduces_to_cocycle
-- name    : GlobalTheory.T.quasiLog_reduces_to_cocycle
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:11:03.671478+00:00
-- url     : https://prove2.me/theorems/906547ab-fa4f-539d-9450-bcf9d81b36a9
-- title:
--   T: quasi Log reduces to cocycle
-- statement:
--   The T construction uses the quasi Log reduces to cocycle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiLogReducesStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiLogReducesStatement.lean#L8-L9

import Mathlib
import Definitions.hex_29.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogReduces
import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_31.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogReducesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.quasiLog_reduces_to_cocycle : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p] (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) k) (h : IsLaw μ), (∀ f ∈ quasiLog p h, ∃ c w, Red p (cob1 (fun i => Katz.lift p (μ i)) f) c ∧ RedV p (lin f) w) ∧ ∀ f ∈ quasiLog p h, ∀ c, Red p (cob1 (fun i => Katz.lift p (μ i)) f) c → IsCoc μ c := by sorry
