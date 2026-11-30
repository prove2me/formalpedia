-- Prove2me | Theorems.hex_76.hex_b4.Thm_GlobalTheory_FockAlg_HarmStable_fockHarmonicsFirstMember_kStable
-- name    : GlobalTheory.FockAlg.HarmStable.fockHarmonicsFirstMember_kStable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:21:14.597214+00:00
-- url     : https://prove2.me/theorems/76b4f144-bcfe-52a2-9555-f54c387938d8
-- title:
--   Harm Stable: fock Harmonics First Member k Stable
-- statement:
--   The Harm Stable construction uses the fock Harmonics First Member k Stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockHarmonicsGradedCompactStable.lean#L189-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockHarmonicsGradedCompactStable.lean#L189-L195

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_fb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommuteStatement
import Definitions.hex_d4.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicsGradedCompactStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
open GlobalTheory GlobalTheory.FockAlg GlobalTheory.FockAlg.HarmStable
variable {p q r s : ℕ}

theorem GlobalTheory.FockAlg.HarmStable.fockHarmonicsFirstMember_kStable : KStable (fockAct1 p q r s) (sub1 p q r s) ∧
    KStable (fockAct2 p q r s) (sub1 p q r s) := by sorry
