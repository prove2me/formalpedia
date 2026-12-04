-- Prove2me | Theorems.hex_5e.hex_d7.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_Rz_closure
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.Rz_closure
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:05:55.501067+00:00
-- url     : https://prove2.me/theorems/5ed79886-7d6d-51aa-a2b8-1afd0b8b3ef0
-- title:
--   JA: Rz closure
-- statement:
--   The JA construction uses the Rz closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAAsm.lean#L466-L490
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAAsm.lean#L466-L490

import Definitions.hex_a0.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAQQ
import Definitions.hex_58.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDAsm
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_e4.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SeminormCompletion
import Definitions.hex_6a.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt MeasureTheory
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
open NumberField Formalism.FourierDecayAlt.P.CutMP Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
  [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)] [∀ x, FiniteDimensional ℂ (Wq x)]
variable {S : C.HidaSetting E Wp Wq} {T : ∀ v : Fin S.f, D.LevTower S.G.k S.G.r (Wp (S.pl v)) (Wq (S.pl v))} {v : Fin S.f}
variable {e : M.Ty (D.parOf S v) → ℂ → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))} {Bg Dh Oh : ℝ}
variable {L : R.LevelData (MA.A (D.parOf S v) (MA.DQ (D.parOf S v))) (D.parOf S v).r}

theorem Formalism.FourierDecayAlt.P.CutMP.JA.Rz_closure
    (hFF : ∀ Θ : OpT S v, IsAAOp S T v Θ → ∀ J ∈ smoothFormsPositiveCone S T v, B.opApply Θ J ∈ smoothFormsPositiveCone S T v ∧ B.opAdj Θ J ∈ smoothFormsPositiveCone S T v)
    (hBddR : ∀ b ∈ MA.bddSet (D.parOf S v) L, ∃ Θ : OpT S v, Good S T v Bg Dh Oh Θ ∧ Lt S T v Bg Θ ∧
      ∀ J ∈ smoothFormsPositiveCone S T v, MA.actA (D.parOf S v) b (trJ S T v e J) = trJ S T v e (B.opApply Θ J)) :
    ∀ b ∈ Submonoid.closure (MA.bddSet (D.parOf S v) L), Rz S T v e Bg Dh Oh 0 b := by sorry
