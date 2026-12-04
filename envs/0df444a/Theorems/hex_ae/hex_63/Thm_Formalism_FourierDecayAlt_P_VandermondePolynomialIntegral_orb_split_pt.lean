-- Prove2me | Theorems.hex_ae.hex_63.Thm_Formalism_FourierDecayAlt_P_VandermondePolynomialIntegral_orb_split_pt
-- name    : Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral.orb_split_pt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T18:16:51.70723+00:00
-- url     : https://prove2.me/theorems/ae63fdd9-33f4-5116-87a4-14f75434175e
-- title:
--   Vandermonde Polynomial Integral: orb split pt
-- statement:
--   The Vandermonde Polynomial Integral construction uses the orb split pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OrbSplitPt.lean#L173-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OrbSplitPt.lean#L173-L180

import Definitions.hex_76.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopFirstOfParts
import Definitions.hex_d8.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Imports
import Definitions.hex_94.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbSplitPt
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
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
open Matrix MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate ENNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral.orb_split_pt (Bs : B.RealPlaceData k r Wp Wq) (γ : B.Mat k r) (θ : B.SS k r → ℝ) (F : B.Mat k r → (Wq →L[ℂ] Wp))
    (x y : Mt k r × Mt k r) :
    θ (x, y) • D.orbIntegrand Bs γ F (x, y) =
      (((θ (x, y) : ℝ) : ℂ) * psi k r Bs.z cStd (Matrix.of x.2)) •
        (Bs.π (Matrix.of x.1)).comp (rint Bs F ((Matrix.of x.1)⁻¹ * (Matrix.of x.2)⁻¹ * γ) y) := by sorry
