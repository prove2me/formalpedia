-- Prove2me | Theorems.hex_81.hex_26.Thm_GlobalTheory_FockDegree_omAct_I_Jm_homog
-- name    : GlobalTheory.FockDegree.omAct_I_Jm_homog
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:23:16.492137+00:00
-- url     : https://prove2.me/theorems/812676bd-0a48-5a49-bdb6-34ee2c022d7b
-- title:
--   Fock Degree: om Act I Jm homog
-- statement:
--   The Fock Degree construction uses the om Act I Jm homog property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockKsetPreservesHomogeneousDegree.lean#L108-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockKsetPreservesHomogeneousDegree.lean#L108-L123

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

theorem GlobalTheory.FockDegree.omAct_I_Jm_homog (p q r s d : ℕ) (P : Pol p q r s) (hP : P ∈ homog (Ix p q × Ix r s) d) :
    omAct p q r s (Matrix.reindex (lineEquiv p q r s).symm (lineEquiv p q r s).symm
      (Complex.I • Jm _ _)) P =
    (Complex.I * ((d : ℝ) + (Fintype.card (Ln p q r s) : ℝ) / 2 : ℝ)) • P := by sorry
