-- Prove2me | Theorems.hex_7d.hex_2e.Thm_GlobalTheory_FockDiag_tens_inj
-- name    : GlobalTheory.FockDiag.tens_inj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T08:47:39.893433+00:00
-- url     : https://prove2.me/theorems/7d2e20a2-1d1b-570c-984f-11e48d7a438b
-- title:
--   Fock Diag: tens inj
-- statement:
--   The Fock Diag construction uses the tens inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockDegreeLeSpanInvariantVectors.lean#L103-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockDegreeLeSpanInvariantVectors.lean#L103-L111

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryWStatement
import Definitions.hex_78.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDegreeSpaceFiniteDimensionalStatement
import Definitions.hex_5c.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionFockDegreeFormulaStatement
import Definitions.hex_ef.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteWeightComplementaryArchimedeanSchwarStatement
import Definitions.hex_33.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzMemL2
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParsevalFundamentalDomainTheta
import Definitions.hex_4c.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDegreeLeSpanInvariantVectors
import Theorems.hex_a5.hex_80.Thm_GlobalTheory_AutFunCounterexample_tens_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.FockDiag
open scoped InnerProductSpace
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.FockDiag.tens_inj {R : (κ → AF F) → ℂ} (hR0 : R 0 ≠ 0) (hR : ∀ f : SInf F κ, Rest (evI F) (⇑f) R)
    {f g : SInf F κ} (h : tens (evI F) (⇑f) R = tens (evI F) (⇑g) R) : f = g := by sorry
