-- Prove2me | Theorems.hex_4f.hex_a0.Thm_Formalism_FourierDecayAlt_P_CutBP_PolTop_orbital_integrand_linear
-- name    : Formalism.FourierDecayAlt.P.CutBP.PolTop.orbital_integrand_linear
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:43:09.509379+00:00
-- url     : https://prove2.me/theorems/4fa0f295-d2e4-5b01-bb50-3b82bbeef9e7
-- title:
--   Pol Top: orbital integrand linear
-- statement:
--   The Pol Top construction uses the orbital integrand linear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFIdPolTop.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFIdPolTop.lean#L12-L22

import Definitions.hex_90.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPol
import Definitions.hex_99.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPolTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.PolTop
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutBP.PolTop.orbital_integrand_linear {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] (Bs : B.RealPlaceData k r Wp Wq) (γ : B.Mat k r)
    (H₁ H₂ : B.Mat k r → (Wq →L[ℂ] Wp)) (a b : ℂ) (p : B.SS k r) :
    D.orbIntegrand Bs γ (fun g => a • H₁ g + b • H₂ g) p =
      a • D.orbIntegrand Bs γ H₁ p + b • D.orbIntegrand Bs γ H₂ p := by sorry
