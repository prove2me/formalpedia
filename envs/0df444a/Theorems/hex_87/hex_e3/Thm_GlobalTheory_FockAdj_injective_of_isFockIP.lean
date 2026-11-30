-- Prove2me | Theorems.hex_87.hex_e3.Thm_GlobalTheory_FockAdj_injective_of_isFockIP
-- name    : GlobalTheory.FockAdj.injective_of_isFockIP
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:21:05.799811+00:00
-- url     : https://prove2.me/theorems/87e388f0-3998-5467-819f-e2b8d9709b27
-- title:
--   Fock Adj: injective of is Fock IP
-- statement:
--   The Fock Adj construction uses the injective of is Fock IP property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockAdjointOrthogonalInjective.lean#L40-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockAdjointOrthogonalInjective.lean#L40-L48

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_3f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineMatrixKroneckerLeftFactorEqZeroOfIsPC
import Definitions.hex_01.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockAdjointOrthogonalInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockAdj
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
variable {σ : Type} [DecidableEq σ] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ι : MvPolynomial σ ℂ →ₗ[ℂ] H}

theorem GlobalTheory.FockAdj.injective_of_isFockIP (hι : IsFockIP ι) : Function.Injective ι := by sorry
