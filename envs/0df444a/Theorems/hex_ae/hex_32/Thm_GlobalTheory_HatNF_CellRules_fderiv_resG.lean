-- Prove2me | Theorems.hex_ae.hex_32.Thm_GlobalTheory_HatNF_CellRules_fderiv_resG
-- name    : GlobalTheory.HatNF.CellRules.fderiv_resG
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:10:30.998709+00:00
-- url     : https://prove2.me/theorems/ae323cd8-bb35-50c0-b5a4-7a354193e24a
-- title:
--   Cell Rules: fderiv res G
-- statement:
--   The Cell Rules construction uses the fderiv res G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CellMulExp.lean#L308-L364
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CellMulExp.lean#L308-L364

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
import Theorems.hex_96.hex_47.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_hX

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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem GlobalTheory.HatNF.CellRules.fderiv_resG {D : Set (Mx k r)} {Ψ : Mx k r → E} (hS : SmoothLev k r 0 D Ψ) (hg : g ∈ Glev k r (Fin.last r))
    {c : Fin r → ℂ} (hc : c ∈ OmX r) (hx : wCell k r (Fin.last r) c * g ∈ D) (a : Fin r) (s : ℂ) :
    fderiv ℝ (fun c' => resG k r (Fin.last r) Ψ c' g) c (Pi.single a (s * c a)) =
      resG k r (Fin.last r) (RdV (hX k a a s) Ψ) c g +
        ((((Mdim k r a - 1 : ℕ) : ℝ) * s.re : ℝ) : ℂ) • resG k r (Fin.last r) Ψ c g := by sorry
