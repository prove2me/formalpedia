-- Prove2me | Theorems.hex_5c.hex_6c.Thm_P2M_Formalism_FourierDecayAlt_P_CutSE_act_one__a0a5a19cd4e8
-- name    : P2M_Formalism_FourierDecayAlt_P_CutSE_act_one__a0a5a19cd4e8
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:58:11.745455+00:00
-- url     : https://prove2.me/theorems/5c6cd330-9d46-5750-9660-87b50e8d06e9
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut SE act one  a0a5a19cd4e8: P2 M Formalism Fourier Decay Alt P Cut SE act one  a0a5a19cd4e8
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut SE act one  a0a5a19cd4e8 construction uses the P2 M Formalism Fourier Decay Alt P Cut SE act one  a0a5a19cd4e8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ExpansionSiteZeroInduction.lean#L105-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ExpansionSiteZeroInduction.lean#L105-L115

import Definitions.hex_09.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSE2
import Definitions.hex_01.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpansionSiteZeroInduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
  {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)} {S : Type} [Fintype S] [DecidableEq S]

theorem P2M_Formalism_FourierDecayAlt_P_CutSE_act_one__a0a5a19cd4e8 (v : Ix S → RadSp k r z z' π π') : act (1 : SlopeTestRemainingChoices S (Pr (RadSp k r z z' π π'))) v = v := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutSE».«act_one'» := P2M_Formalism_FourierDecayAlt_P_CutSE_act_one__a0a5a19cd4e8
