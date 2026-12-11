-- Prove2me | Theorems.hex_c9.hex_3b.Thm_GlobalTheory_DegVal_ValInt_isIntDeg_of_valBound
-- name    : GlobalTheory.DegVal.ValInt.isIntDeg_of_valBound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T14:04:54.399756+00:00
-- url     : https://prove2.me/theorems/c93b8dd5-1285-59d6-aae2-16f357360399
-- title:
--   Val Int: is Int Deg of val Bound
-- statement:
--   The Val Int construction uses the is Int Deg of val Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralInConeDegreeOfValuativeBound.lean#L65-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralInConeDegreeOfValuativeBound.lean#L65-L95

import Mathlib
import Definitions.hex_e7.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenRatios
import Definitions.hex_70.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormNegCmConstantEqAtAllEmbeddings
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_ce.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfForallRealValuationLeOneStatement
import Definitions.hex_4e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralInConeDegreeOfValuativeBound
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.DegCmp GlobalTheory.DegVal GlobalTheory.CovTop ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open scoped ENNReal NNReal
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DegVal GlobalTheory.DegVal.ValInt

theorem GlobalTheory.DegVal.ValInt.isIntDeg_of_valBound : ∀ (K V Ω : Type) [Field K] [AddCommGroup V] [Module K V] [Field Ω] [Algebra K Ω]
    (ev : V →ₗ[K] Ω), CharZero K → FiniteDimensional K V → (⊤ : IntermediateField K Ω).FG →
    ∀ (τ : ℕ) (t : Ω), ValBound ev τ t → IsIntDeg ev τ t := by sorry
