-- Prove2me | Theorems.hex_d9.hex_58.Thm_P2M_Formalism_FourierDecayAlt_P_PBG_AAop_zero__b3e62ca9de34
-- name    : P2M_Formalism_FourierDecayAlt_P_PBG_AAop_zero__b3e62ca9de34
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:48:54.656537+00:00
-- url     : https://prove2.me/theorems/d9581a1f-9857-5169-8703-f125ca9765bf
-- title:
--   P2 M Formalism Fourier Decay Alt P PBG AAop zero  b3e62ca9de34: P2 M Formalism Fourier Decay Alt P PBG AAop zero  b3e62ca9de34
-- statement:
--   The P2 M Formalism Fourier Decay Alt P PBG AAop zero  b3e62ca9de34 construction uses the P2 M Formalism Fourier Decay Alt P PBG AAop zero  b3e62ca9de34 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/VLetZeroNear.lean#L46-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/VLetZeroNear.lean#L46-L53

import Definitions.hex_24.hex_64.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstDerivativeAtNormalSet
import Definitions.hex_f3.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VLetZeroNear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem P2M_Formalism_FourierDecayAlt_P_PBG_AAop_zero__b3e62ca9de34 (m : ℕ) (hm : m ≤ r) (u : ℂ) (g : Q.Mx k r) :
    C3.AAop k r m hm u (fun _ : Q.Mx k r => (0 : E)) g = 0 := by sorry

alias «Formalism».«FourierDecayAlt».«P».«PBG».«AAop_zero'» := P2M_Formalism_FourierDecayAlt_P_PBG_AAop_zero__b3e62ca9de34
