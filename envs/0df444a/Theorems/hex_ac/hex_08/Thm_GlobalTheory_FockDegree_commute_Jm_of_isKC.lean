-- Prove2me | Theorems.hex_ac.hex_08.Thm_GlobalTheory_FockDegree_commute_Jm_of_isKC
-- name    : GlobalTheory.FockDegree.commute_Jm_of_isKC
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:23:03.624753+00:00
-- url     : https://prove2.me/theorems/ac08c827-ce09-5b2e-9f46-4eee600c273d
-- title:
--   Fock Degree: commute Jm of is KC
-- statement:
--   The Fock Degree construction uses the commute Jm of is KC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockKsetPreservesHomogeneousDegree.lean#L61-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockKsetPreservesHomogeneousDegree.lean#L61-L70

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_fc.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockKsetPreservesHomogeneousDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockDegree
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg

theorem GlobalTheory.FockDegree.commute_Jm_of_isKC {p q : ℕ} (X : Mat p q) (hX : IsKC X) : Commute X (Jm p q) := by sorry
