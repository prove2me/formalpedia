-- Prove2me | Theorems.hex_67.hex_38.Thm_GlobalTheory_FockDecay_dil_monomial
-- name    : GlobalTheory.FockDecay.dil_monomial
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T09:01:34.058444+00:00
-- url     : https://prove2.me/theorems/6738f3bd-d5d0-4be0-83bb-ec00f0aa8e6e
-- title:
--   Fock Decay: dil monomial
-- statement:
--   The Fock Decay construction uses the dil monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DilMonomial.lean#L33-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DilMonomial.lean#L33-L47

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_b8.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_FockSingularValues
import Definitions.hex_8c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DilMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockDecay
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix

theorem GlobalTheory.FockDecay.dil_monomial {p q n : ℕ} (u : Ix p q → ℝ) (α : Ln p q n 0 →₀ ℕ) (c : ℂ) :
    dil n u (MvPolynomial.monomial α c) =
      ((Real.exp (∑ l : Ln p q n 0, ((α l : ℝ) + 1 / 2) * u l.1) : ℝ) : ℂ) • MvPolynomial.monomial α c := by sorry
