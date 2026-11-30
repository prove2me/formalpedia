-- Prove2me | Theorems.hex_4c.hex_f2.Thm_P2M_Formalism_FourierDecayAlt_P_BetaSesquilinearity__Q_ac_6158466ce3b3
-- name    : P2M_Formalism_FourierDecayAlt_P_BetaSesquilinearity__Q_ac_6158466ce3b3
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T14:27:14.845402+00:00
-- url     : https://prove2.me/theorems/4cf2aaae-c311-4b47-8e54-4862a3f11b42
-- title:
--   P2 M Formalism Fourier Decay Alt P Beta Sesquilinearity  Q ac 6158466ce3b3: P2 M Formalism Fourier Decay Alt P Beta Sesquilinearity  Q ac 6158466ce3b3
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Beta Sesquilinearity  Q ac 6158466ce3b3 construction uses the P2 M Formalism Fourier Decay Alt P Beta Sesquilinearity  Q ac 6158466ce3b3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BetaSesquilinearity.lean#L1123-L1123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BetaSesquilinearity.lean#L1123-L1123

import Definitions.hex_08.hex_00.Def_Formalism_HermitianCurvature_StatementB
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.BetaSesquilinearity
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]

theorem P2M_Formalism_FourierDecayAlt_P_BetaSesquilinearity__Q_ac_6158466ce3b3 (D : RealPlaceData k r Wp Wq) : μQ D ≪ volume.restrict (Qset D) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«BetaSesquilinearity».«μQ_ac» := P2M_Formalism_FourierDecayAlt_P_BetaSesquilinearity__Q_ac_6158466ce3b3
