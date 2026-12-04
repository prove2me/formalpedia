-- Prove2me | Theorems.hex_5f.hex_ff.Thm_GlobalTheory_HatNF_CellRules_rdV_left
-- name    : GlobalTheory.HatNF.CellRules.rdV_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:10:58.023005+00:00
-- url     : https://prove2.me/theorems/5fff8795-a107-5e32-9cc3-008e637663fe
-- title:
--   Cell Rules: rd V left
-- statement:
--   The Cell Rules construction uses the rd V left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CellMulExp.lean#L192-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CellMulExp.lean#L192-L219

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
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_96.hex_47.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_hX
import Theorems.hex_ea.hex_6a.Thm_Formalism_FourierDecayAlt_Q_EabLie_rdV_left
import Theorems.hex_c8.hex_c3.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_rdV_left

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

theorem GlobalTheory.HatNF.CellRules.rdV_left {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hg : g ∈ Glev k r (Fin.last r)) {c : Fin r → ℂ}
    (hc : c ∈ OmX r) (Ψ : Mx k r → E)
    (hΨ : ∀ n ∈ Formalism.QuantumDeterminants.Nset k r, Ψ (n * (wCell k r (Fin.last r) c * g)) =
      psi k r z cStd n • Ψ (wCell k r (Fin.last r) c * g))
    {a b : Fin r} (hab : b.val < a.val) (s : ℂ) :
    RdV (hX k a b s) Ψ (wCell k r (Fin.last r) c * g) =
      (if a.val = b.val + 1 then s * (c a / c b) - star (s * (c a / c b)) else 0) •
        Ψ (wCell k r (Fin.last r) c * g) := by sorry
