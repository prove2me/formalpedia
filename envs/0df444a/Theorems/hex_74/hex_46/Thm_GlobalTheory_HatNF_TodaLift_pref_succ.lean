-- Prove2me | Theorems.hex_74.hex_46.Thm_GlobalTheory_HatNF_TodaLift_pref_succ
-- name    : GlobalTheory.HatNF.TodaLift.pref_succ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:16:39.477097+00:00
-- url     : https://prove2.me/theorems/74466f93-df68-5164-91af-00540a1c81e5
-- title:
--   Toda Lift: pref succ
-- statement:
--   The Toda Lift construction uses the pref succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsPolyDiffOpRadialPartEqShiftedOperator.lean#L226-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsPolyDiffOpRadialPartEqShiftedOperator.lean#L226-L242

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
import Definitions.hex_8f.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAlgebraFacts
import Definitions.hex_e3.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPolyDiffOpRadialPartEqShiftedOperator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.TodaLift
open Matrix Filter Topology Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.Q Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.Qx5 GlobalTheory.HatNF.CellRules
noncomputable section
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Set (Mx k r)}
variable {g : Mx k r} {c : Fin r → ℂ}
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
variable {z z' : Fin (2 * r + k + 1) → ℂ} {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
omit [FiniteDimensional ℂ Wp]

theorem GlobalTheory.HatNF.TodaLift.pref_succ (X : ActualOps k r z z' π π') (L : R.LevelData (Pr (RadSp k r z z' π π')) r)
    (hL : IsActualLevel X L) (Y : ℂ) (n : ℕ) (hn : n < r) (Φ : RadSp k r z z' π π') (c : Fin r → ℂ) (g : Mx k r) :
    ((JCx2.rma_pref L Y (n + 1) 0 0).1 Φ : Fn k r (Wq →L[ℂ] Wp)) c g =
        Y • ((JCx2.rma_pref L Y n 0 0).1 Φ : Fn k r (Wq →L[ℂ] Wp)) c g +
          pOp ⟨n, hn⟩ (fun c' => ((JCx2.rma_pref L Y n 0 0).1 Φ : Fn k r (Wq →L[ℂ] Wp)) c' g) c -
          c ⟨n, hn⟩ • ((JCx2.rma_pref L Y n 1 0).1 Φ : Fn k r (Wq →L[ℂ] Wp)) c g ∧
      ((JCx2.rma_pref L Y (n + 1) 1 0).1 Φ : Fn k r (Wq →L[ℂ] Wp)) c g =
        (c ⟨n, hn⟩)⁻¹ • ((JCx2.rma_pref L Y n 0 0).1 Φ : Fn k r (Wq →L[ℂ] Wp)) c g := by sorry
