-- Prove2me | Theorems.hex_5a.hex_99.Thm_GlobalTheory_LowStable_fockAct2_apply_eq
-- name    : GlobalTheory.LowStable.fockAct2_apply_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:06:44.854877+00:00
-- url     : https://prove2.me/theorems/5a99d6ee-56a5-581f-a027-50275034fca0
-- title:
--   Low Stable: fock Act2 apply eq
-- statement:
--   The Low Stable construction uses the fock Act2 apply eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowIrreducibleKStable.lean#L46-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowIrreducibleKStable.lean#L46-L53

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

theorem GlobalTheory.LowStable.fockAct2_apply_eq {P Q R S : ℕ} (Z : Mat R S) (g : Pol P Q R S) :
    fockAct2 P Q R S Z g = ∑ c, ∑ d, Z c d • ∑ a, omE (a, c) (a, d) g := by sorry
