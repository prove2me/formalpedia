-- Prove2me | Theorems.hex_7e.hex_c6.Thm_GlobalTheory_HatNF_CellRules_gauge_update
-- name    : GlobalTheory.HatNF.CellRules.gauge_update
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:10:36.558154+00:00
-- url     : https://prove2.me/theorems/7ec6f48d-75c5-523a-ad73-6d8ba5db9e5f
-- title:
--   Cell Rules: gauge update
-- statement:
--   The Cell Rules construction uses the gauge update property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CellMulExp.lean#L294-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CellMulExp.lean#L294-L304

import Mathlib
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
import Definitions.hex_4d.hex_c7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EventuallyLevelPointMemOpen
import Definitions.hex_10.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLTorus
import Definitions.hex_56.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableCsmul
import Definitions.hex_de.hex_c5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainFirstIdentity
import Definitions.hex_da.hex_f2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeylCellRange_ReflectionMultiplicationOnBigCell
import Definitions.hex_13.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PolyLiftOfSmoothComm
import Definitions.hex_03.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuantumMinorSumPolynomialOperator
import Definitions.hex_e5.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CellMulExp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.CellRules
open Matrix Filter Topology Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.Q Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {k r : ℕ}
variable {g : Mx k r}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem GlobalTheory.HatNF.CellRules.gauge_update (c : Fin r → ℂ) (a : Fin r) (w : ℂ) :
    (∏ l : Fin r, (if l.val < (Fin.last r).val then ‖Function.update c a (c a * Complex.exp w) l‖ ^ (Mdim k r l - 1)
      else 1) : ℝ) =
      Real.exp (((Mdim k r a - 1 : ℕ) : ℝ) * w.re) *
        ∏ l : Fin r, (if l.val < (Fin.last r).val then ‖c l‖ ^ (Mdim k r l - 1) else 1) := by sorry
