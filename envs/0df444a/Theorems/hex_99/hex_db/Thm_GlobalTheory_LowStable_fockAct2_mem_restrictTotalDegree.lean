-- Prove2me | Theorems.hex_99.hex_db.Thm_GlobalTheory_LowStable_fockAct2_mem_restrictTotalDegree
-- name    : GlobalTheory.LowStable.fockAct2_mem_restrictTotalDegree
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:07:26.738843+00:00
-- url     : https://prove2.me/theorems/99db1c3a-3b97-590f-a2d4-c809be78f4b7
-- title:
--   Low Stable: fock Act2 mem restrict Total Degree
-- statement:
--   The Low Stable construction uses the fock Act2 mem restrict Total Degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowIrreducibleKStable.lean#L55-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowIrreducibleKStable.lean#L55-L66

import Mathlib
import Definitions.hex_b9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EabIsKCInr
import Definitions.hex_3d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommute
import Definitions.hex_4f.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowIrreducibleKStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH
open GlobalTheory GlobalTheory.LowStable

theorem GlobalTheory.LowStable.fockAct2_mem_restrictTotalDegree {P Q R S : ℕ} (D : ℕ) (Z : Mat R S) (hZ : IsKC Z)
    (g : Pol P Q R S) (hg : g ∈ restrictTotalDegree (Ln P Q R S) ℂ D) :
    fockAct2 P Q R S Z g ∈ restrictTotalDegree (Ln P Q R S) ℂ D := by sorry
