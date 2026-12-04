-- Prove2me | Theorems.hex_5a.hex_91.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_adjoint_list_preserves_smooth_forms
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.adjoint_list_preserves_smooth_forms
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:10:28.100474+00:00
-- url     : https://prove2.me/theorems/5a91067c-8ace-5ea0-8bc5-1ae57c0059be
-- title:
--   JA: adjoint list preserves smooth forms
-- statement:
--   The JA construction uses the adjoint list preserves smooth forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAAsm.lean#L364-L370
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAAsm.lean#L364-L370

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

theorem Formalism.FourierDecayAlt.P.CutMP.JA.adjoint_list_preserves_smooth_forms (hFF : ∀ Θ : OpT S v, IsAAOp S T v Θ → ∀ J ∈ smoothFormsPositiveCone S T v, B.opApply Θ J ∈ smoothFormsPositiveCone S T v ∧ B.opAdj Θ J ∈ smoothFormsPositiveCone S T v)
    (l : List (OpT S v)) (hl : ∀ Θ ∈ l, IsAAOp S T v Θ) : ∀ {J : GFn S v}, J ∈ smoothFormsPositiveCone S T v → adjL S v l J ∈ smoothFormsPositiveCone S T v := by sorry
