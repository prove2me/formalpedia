-- Prove2me | Theorems.hex_cf.hex_e0.Thm_P2M_CompanionTheory_D_Upq_Coef_fdeg_gap__7aa53f0f013b
-- name    : P2M_CompanionTheory_D_Upq_Coef_fdeg_gap__7aa53f0f013b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:13:18.865116+00:00
-- url     : https://prove2.me/theorems/cfe0954c-2254-585c-ad7a-575dd4f3f797
-- title:
--   P2 M Companion Theory D Upq Coef fdeg gap  7aa53f0f013b: P2 M Companion Theory D Upq Coef fdeg gap  7aa53f0f013b
-- statement:
--   The P2 M Companion Theory D Upq Coef fdeg gap  7aa53f0f013b construction uses the P2 M Companion Theory D Upq Coef fdeg gap  7aa53f0f013b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/HeckeCoefficientDegrees/DegreeHcOfGoodPresentFamily.lean#L42-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/HeckeCoefficientDegrees/DegreeHcOfGoodPresentFamily.lean#L42-L48

import Mathlib
import Definitions.hex_5b.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianFormalDegree_VUnitInvVal
import Definitions.hex_a3.hex_61.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJmuDegG
import Definitions.hex_de.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdCons
import Definitions.hex_12.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_TransportInt
import Definitions.hex_d9.hex_47.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_HeckeCoefficientDegrees_NormDeg
import Definitions.hex_44.hex_14.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_HeckeCoefficientDegrees_DegreeHcOfGoodPresentFamily
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology
open scoped InnerProductSpace ENNReal
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.Coef
open ReciprocityTheory.ChartRestriction.DS

theorem P2M_CompanionTheory_D_Upq_Coef_fdeg_gap__7aa53f0f013b (n : ℕ) (ε : Fin n → Bool) : ∃ c : ℝ, 0 < c ∧
    ∀ (lam : Fin n → ℝ) (h : ℝ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (v : H),
      Formalism.QuantumDeterminants.IsHCParam lam → PI.UpqRep.IsDS ε lam σ → Formalism.QuantumDeterminants.GapAtLeast ε lam h →
      120 * (n : ℝ) ^ 3 ≤ h → 1 ≤ pOf ε → 1 ≤ qOf ε → v ≠ 0 →
      PI.UpqRep.fdegOf (PI.UpqRep.muG ε) σ v = c * PI.UpqRep.fdegHC lam := by sorry

alias «CompanionTheory».«D».«Upq».«Coef».«fdeg_gap'» := P2M_CompanionTheory_D_Upq_Coef_fdeg_gap__7aa53f0f013b
