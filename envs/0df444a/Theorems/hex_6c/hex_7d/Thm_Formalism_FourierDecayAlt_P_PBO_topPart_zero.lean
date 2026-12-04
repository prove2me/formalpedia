-- Prove2me | Theorems.hex_6c.hex_7d.Thm_Formalism_FourierDecayAlt_P_PBO_topPart_zero
-- name    : Formalism.FourierDecayAlt.P.PBO.topPart_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:50:37.15551+00:00
-- url     : https://prove2.me/theorems/6c7d2109-4de0-598a-9b7a-5e4bfaf2d75b
-- title:
--   PBO: top Part zero
-- statement:
--   The PBO construction uses the top Part zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WordCorrespondence.lean#L38-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WordCorrespondence.lean#L38-L54

import Definitions.hex_33.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StandardPairingDecay
import Definitions.hex_d8.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordCorrespondence
import Theorems.hex_1b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_form
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBO
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.P5

theorem Formalism.FourierDecayAlt.P.PBO.topPart_zero {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {S : Type} [Fintype S]
    [DecidableEq S] (P : M.Par) (z z' : Fin (2 * P.r + P.k + 1) → ℂ) (π : Mx P.k P.r → (Wp →L[ℂ] Wp))
    (π' : Mx P.k P.r → (Wq →L[ℂ] Wq)) (μ : Measure (Mt P.k P.r))
    (L : R.LevelData (Pr (RadSp P.k P.r z z' π π')) P.r) (st : Fr.Start (Pr (RadSp P.k P.r z z' π π')))
    (K : Fin (P.r + 1) → Submodule ℂ (RadSp P.k P.r z z' π π')) (w : List (Letter ℂ S))
    (hTop : TopP P z z' π π' μ L st K w) (hr : P.r = 0) (x y : Ix S → RadSp P.k P.r z z' π π')
    (hx : InK (K 0) x) (hy : InK (K 0) y) (c : Fin P.r → ℂ) (hc : c ∈ OmX P.r) :
    Integrable (fun g : Mt P.k P.r => topDens L st w x y c (Matrix.of g)) μ ∧
      ∀ (s : ℂ) (Wv Wv' : Module.End ℂ (RadSp P.k P.r z z' π π')),
        multiplicationOperator Wv (fun _ g => fsv s (P5.zeta P.k P.r z z' g)) → multiplicationOperator Wv' (fun _ g => fsv (-s) (P5.zeta P.k P.r z z' g)) →
        ∫ g : Mt P.k P.r, fsv s (P5.zeta P.k P.r z z' (Matrix.of g)) * topDens L st w x y c (Matrix.of g) ∂μ =
          P5.form μ 0 (P5.act (RRi L st 0 w) (act (Vw (mkP Wv Wv') s w) x)) y c := by sorry
