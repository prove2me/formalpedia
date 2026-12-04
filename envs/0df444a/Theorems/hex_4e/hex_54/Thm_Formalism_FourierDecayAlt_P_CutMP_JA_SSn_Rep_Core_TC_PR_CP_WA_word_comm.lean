-- Prove2me | Theorems.hex_4e.hex_54.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_CP_WA_word_comm
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.CP.WA.word_comm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:47:05.193607+00:00
-- url     : https://prove2.me/theorems/4e54d9e7-ee78-5b74-8c97-f14601a7758d
-- title:
--   WA: word comm
-- statement:
--   The WA construction uses the word comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRCPWordAsm.lean#L320-L353
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRCPWordAsm.lean#L320-L353

import Definitions.hex_a1.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRCoreCut
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_16.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRCPWordAsm
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q NumberField
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.CP
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.CP.WA
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.CP.WA.word_comm (hS : RcSmooth) (hC : RcComm) {D : Set (Q.Mx k r)} (hD : IsOpen D)
    {J : Q.Mx k r → (Wq →L[ℂ] Wp)} (hJs : Q.SmoothLev k r (Fin.last r) D J) {A : Q.Mx k r} (hA : GLc k r A)
    (L₀ : Wq →L[ℂ] Wq) (hAJ : ∀ g ∈ Q.Glev k r (Fin.last r) ∩ D, Rc A J g = (J g).comp L₀) :
    ∀ w : List (Q.Mx k r), (∀ Z ∈ w, GLc k r Z) → ∀ g ∈ Q.Glev k r (Fin.last r) ∩ D,
      Rc A (wordR w J) g = (wordR w J g).comp L₀ +
        ∑ i ∈ Finset.range w.length, wordR (w.set i (A * w.getD i 0 - w.getD i 0 * A)) J g := by sorry
