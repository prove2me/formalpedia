-- Prove2me | Theorems.hex_b4.hex_5d.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Jv_add
-- name    : Formalism.FourierDecayAlt.P.BetaSesquilinearity.Jv_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T14:32:10.154988+00:00
-- url     : https://prove2.me/theorems/b45dff16-e48b-460b-bf8d-85691b3db40b
-- title:
--   Beta Sesquilinearity: Jv add
-- statement:
--   The Beta Sesquilinearity construction uses the Jv add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BetaSesquilinearity.lean#L1323-L1327
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BetaSesquilinearity.lean#L1323-L1327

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
variable {D : RealPlaceData k r Wp Wq} {A : ℝ}

theorem Formalism.FourierDecayAlt.P.BetaSesquilinearity.Jv_add (hJ : JCont D A) {F F' : Mat k r → (Wq →L[ℂ] Wp)} (hF : InCC A 4 F) (hF' : InCC A 4 F')
    (τ : ℝ × ℝ) : ∀ᵐ q ∂μQ D, Jv D τ (F + F') q = Jv D τ F q + Jv D τ F' q := by sorry
