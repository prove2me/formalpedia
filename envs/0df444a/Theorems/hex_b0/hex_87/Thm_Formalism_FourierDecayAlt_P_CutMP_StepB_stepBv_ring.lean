-- Prove2me | Theorems.hex_b0.hex_87.Thm_Formalism_FourierDecayAlt_P_CutMP_StepB_stepBv_ring
-- name    : Formalism.FourierDecayAlt.P.CutMP.StepB.stepBv_ring
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:44:49.76005+00:00
-- url     : https://prove2.me/theorems/b0870eab-dfc5-572c-9adf-c1b34244f7b0
-- title:
--   Step B: step Bv ring
-- statement:
--   The Step B construction uses the step Bv ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRvStepBRules.lean#L220-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRvStepBRules.lean#L220-L304

import Definitions.hex_c8.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepB
import Definitions.hex_a0.hex_ed.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVRules
import Definitions.hex_de.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVGrp
import Definitions.hex_d1.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVCoef
import Definitions.hex_0c.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRvStepBRules
import Theorems.hex_69.hex_e1.Thm_Formalism_FourierDecayAlt_P_A6x9_hb1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ContDiff ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.StepB
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx3 Formalism.FourierDecayAlt.P.WeylCellAction
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.StepB.stepBv_ring {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ} (E : Fin n → Fin n → A) (hE : GlRel E)
    {M : Type} [AddCommGroup M] [Module ℂ M] (Λ : A →ₗ[ℂ] M) (q0 q1 : Fin n) (h01 : q0 ≠ q1) (κ : ℂ)
    {t : ℕ} (a b : Fin (t + 2) → Fin n) (ha0 : a (Fin.last (t + 1)) = q0) (ha1 : a (Fin.last t).castSucc = q1)
    (hb0 : b (Fin.last (t + 1)) = q0) (hb1 : b (Fin.last t).castSucc = q1)
    (haR : ∀ m : Fin t, a m.castSucc.castSucc ≠ q0) (hbR : ∀ m : Fin t, b m.castSucc.castSucc ≠ q0)
    (hR0 : ∀ m : Fin t, ∀ X, Λ (X * E (a m.castSucc.castSucc) q0) = 0) (hR1 : ∀ X, Λ (X * E q1 q0) = Λ X)
    (hL0 : ∀ m : Fin t, ∀ X, Λ (E q0 (b m.castSucc.castSucc) * X) = 0) (hL1 : ∀ X, Λ (E q0 q1 * X) = κ • Λ X)
    (u : ℂ) :
    Λ (qminor E a b u) = Λ (qminor E (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) u * Tm E (u - ((t + 1 : ℕ) : ℂ)) q0 q0) -
      κ • Λ (qminor E (a ∘ Fin.castSucc ∘ Fin.castSucc) (b ∘ Fin.castSucc ∘ Fin.castSucc) u) := by sorry
