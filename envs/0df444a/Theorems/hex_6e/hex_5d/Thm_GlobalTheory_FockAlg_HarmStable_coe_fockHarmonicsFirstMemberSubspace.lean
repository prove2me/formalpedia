-- Prove2me | Theorems.hex_6e.hex_5d.Thm_GlobalTheory_FockAlg_HarmStable_coe_fockHarmonicsFirstMemberSubspace
-- name    : GlobalTheory.FockAlg.HarmStable.coe_fockHarmonicsFirstMemberSubspace
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:21:04.719647+00:00
-- url     : https://prove2.me/theorems/6e5d54fd-b2f2-501d-bf19-eb6e28361070
-- title:
--   Harm Stable: coe fock Harmonics First Member Subspace
-- statement:
--   The Harm Stable construction uses the coe fock Harmonics First Member Subspace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockHarmonicsGradedCompactStable.lean#L185-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockHarmonicsGradedCompactStable.lean#L185-L185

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

theorem GlobalTheory.FockAlg.HarmStable.coe_fockHarmonicsFirstMemberSubspace : (sub1 p q r s : Set (Pol p q r s)) = harm1 p q r s := by sorry
