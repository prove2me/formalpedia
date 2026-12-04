-- Prove2me | Theorems.hex_4b.hex_df.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_Rz_mul
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.Rz_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:12:35.287076+00:00
-- url     : https://prove2.me/theorems/4bdf0b5a-8965-56c3-b443-379bb5403e17
-- title:
--   JA: Rz mul
-- statement:
--   The JA construction uses the Rz mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAAsm.lean#L436-L462
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAAsm.lean#L436-L462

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

theorem Formalism.FourierDecayAlt.P.CutMP.JA.Rz_mul (hFF : ∀ Θ : OpT S v, IsAAOp S T v Θ → ∀ J ∈ smoothFormsPositiveCone S T v, B.opApply Θ J ∈ smoothFormsPositiveCone S T v ∧ B.opAdj Θ J ∈ smoothFormsPositiveCone S T v)
    {k₁ k₂ : ℕ} {x y : MA.A (D.parOf S v) (MA.DQ (D.parOf S v))}
    (hx : Rz S T v e Bg Dh Oh k₁ x) (hy : Rz S T v e Bg Dh Oh k₂ y) : Rz S T v e Bg Dh Oh (k₁ + k₂) (x * y) := by sorry
