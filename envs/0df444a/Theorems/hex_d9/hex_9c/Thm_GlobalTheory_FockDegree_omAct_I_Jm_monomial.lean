-- Prove2me | Theorems.hex_d9.hex_9c.Thm_GlobalTheory_FockDegree_omAct_I_Jm_monomial
-- name    : GlobalTheory.FockDegree.omAct_I_Jm_monomial
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:23:19.463125+00:00
-- url     : https://prove2.me/theorems/d99ce407-48dd-5a25-932b-8a1f8cfb564b
-- title:
--   Fock Degree: om Act I Jm monomial
-- statement:
--   The Fock Degree construction uses the om Act I Jm monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockKsetPreservesHomogeneousDegree.lean#L81-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockKsetPreservesHomogeneousDegree.lean#L81-L106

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

theorem GlobalTheory.FockDegree.omAct_I_Jm_monomial (p q r s : ℕ) (α : Ln p q r s →₀ ℕ) :
    omAct p q r s (Matrix.reindex (lineEquiv p q r s).symm (lineEquiv p q r s).symm
      (Complex.I • Jm _ _)) (MvPolynomial.monomial α 1) =
    (Complex.I * ((α.degree : ℝ) + (Fintype.card (Ln p q r s) : ℝ) / 2 : ℝ)) •
      MvPolynomial.monomial α 1 := by sorry
