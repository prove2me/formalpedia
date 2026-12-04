-- Prove2me | Theorems.hex_81.hex_51.Thm_Formalism_FourierDecayAlt_P_PartialBesselProperness_vLet_TI
-- name    : Formalism.FourierDecayAlt.P.PartialBesselProperness.vLet_TI
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:55:44.996456+00:00
-- url     : https://prove2.me/theorems/815124db-015e-5d24-8308-81dafdb3a861
-- title:
--   Partial Bessel Properness: v Let TI
-- statement:
--   The Partial Bessel Properness construction uses the v Let TI property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RdVZeroOfVanish.lean#L590-L614
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RdVZeroOfVanish.lean#L590-L614

import Definitions.hex_44.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbWords
import Definitions.hex_4a.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftFubiniNormalizedTower
import Definitions.hex_af.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RdVZeroOfVanish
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
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PartialBesselProperness
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k p ρ n : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
open Classical

theorem Formalism.FourierDecayAlt.P.PartialBesselProperness.vLet_TI (Bj : B.RealPlaceData k ρ Wp Wq) (e : p + ρ = n) {Ψ : B.Mat k n → (Wq →L[ℂ] Wp)}
    (hΨ : CkOn ⊤ (GV k n) Ψ) {U : Set (B.Mat k n)} (hU : IsOpen U) (hv : VanishL Bj e Ψ U)
    (z z' : Fin (2 * n + k + 1) → ℂ) (i : ℕ) (hi : i ≤ n) (l : C.Letter) (ε : Fin 2) {y : B.Mat k n}
    (hyU : y ∈ U) (hy : y ∈ GV k n) :
    D.vLet k n z z' i hi l ε (TI Bj e Ψ) y = ∫ x, PBQ.cP Bj x • (if PBQ.GoodP Bj x then
      (Bj.π (Matrix.of x.1.1)).comp (D.vLet k n z z' i hi l ε (fun g => Ψ (sE Bj e x * g)) y) else 0)
        ∂(PBQ.muXP Bj) := by sorry
