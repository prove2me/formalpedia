-- Prove2me | Theorems.hex_97.hex_cd.Thm_P2M_Formalism_FourierDecayAlt_P_B7_piM__eq_c2fc7e946c61
-- name    : P2M_Formalism_FourierDecayAlt_P_B7_piM__eq_c2fc7e946c61
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T23:54:44.1365+00:00
-- url     : https://prove2.me/theorems/97cd9870-c419-467a-b984-0342c934a952
-- title:
--   P2 M Formalism Fourier Decay Alt P B7 pi M  eq c2fc7e946c61: P2 M Formalism Fourier Decay Alt P B7 pi M  eq c2fc7e946c61
-- statement:
--   The P2 M Formalism Fourier Decay Alt P B7 pi M  eq c2fc7e946c61 construction uses the P2 M Formalism Fourier Decay Alt P B7 pi M  eq c2fc7e946c61 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OrbitalIntegralAeConvergenceContinuity.lean#L303-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OrbitalIntegralAeConvergenceContinuity.lean#L303-L305

import Definitions.hex_08.hex_00.Def_Formalism_HermitianCurvature_StatementB
import Definitions.hex_dd.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralZeroFrequencyInvariant
import Definitions.hex_2d.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointnessPolynomiallyBounded
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.B7
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
attribute [local instance] sfG sfW sfN sfW' sfSS
attribute [local instance] properFD

theorem P2M_Formalism_FourierDecayAlt_P_B7_piM__eq_c2fc7e946c61 (D : RealPlaceData k r Wp Wq) {x : Mt k r} (hx : Matrix.of x ∈ UWset k r D.z') :
    piM' D x = D.π' (Matrix.of x) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«B7».«piM'_eq» := P2M_Formalism_FourierDecayAlt_P_B7_piM__eq_c2fc7e946c61
