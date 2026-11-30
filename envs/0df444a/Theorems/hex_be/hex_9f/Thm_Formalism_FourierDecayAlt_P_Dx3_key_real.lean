-- Prove2me | Theorems.hex_be.hex_9f.Thm_Formalism_FourierDecayAlt_P_Dx3_key_real
-- name    : Formalism.FourierDecayAlt.P.Dx3.key_real
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T09:31:20.920057+00:00
-- url     : https://prove2.me/theorems/be9f47db-6cb4-4275-9f26-d9f229943a70
-- title:
--   Dx3: key real
-- statement:
--   The Dx3 construction uses the key real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IntegrableUnipotentNormRpowNeg.lean#L37-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IntegrableUnipotentNormRpowNeg.lean#L37-L100

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_11.hex_d6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceLastLevel
import Definitions.hex_36.hex_34.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PolynomialMapProper
import Definitions.hex_d7.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SectionDecomposition
import Definitions.hex_72.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MajorantEstimate
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Theorems.hex_2b.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx6_Gg__2bb78f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate ENNReal
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx3

theorem Formalism.FourierDecayAlt.P.Dx3.key_real {N N' X Y Gg S θv Fv cR cF CP K1 Kγ A bN M : ℝ} {c : ℕ}
    (hN : 1 ≤ N) (hS : 1 ≤ S) (hSX : S ≤ X) (hY : 1 ≤ Y) (hGg : 0 < Gg)
    (hc : 1 ≤ c) (hXY : X ≤ CP * Y ^ c) (hN'le : N' ≤ Kγ * N * X ^ 2) (hN' : 1 ≤ N') (hYG : Y ≤ K1 * Gg)
    (hθ : θv ≤ N ^ (-M) * S ^ M / cR) (hθ0 : 0 ≤ θv) (hF : Fv ≤ cF * Gg ^ (-A)) (hF0 : 0 ≤ Fv)
    (hcR : 0 < cR) (hcF : 0 ≤ cF) (hCP : 0 < CP) (hK1 : 0 < K1) (hKγ : 0 < Kγ)
    (hM : M = A / c - 2 * bN) (hbN : 0 ≤ bN) (hA : 4 * bN ≤ A / c) :
    θv * Fv ≤ (cF * K1 ^ A * CP ^ (A / c) * Kγ ^ bN / cR) * (N ^ (-(A / c - 3 * bN)) * N' ^ (-bN)) := by sorry
