-- Prove2me | Theorems.hex_a9.hex_a4.Thm_GlobalTheory_BesselNorm_beta_self_eq
-- name    : GlobalTheory.BesselNorm.beta_self_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:00:14.401486+00:00
-- url     : https://prove2.me/theorems/a9a43362-9b70-5258-ba10-6f9b74a1fa60
-- title:
--   Bessel Norm: beta self eq
-- statement:
--   The Bessel Norm construction uses the beta self eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselNormSqEqConstMulArchPairing.lean#L18-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselNormSqEqConstMulArchPairing.lean#L18-L53

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_d9.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_BesselIntegrals_BesselXiIntegrable
import Definitions.hex_ed.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_XiExistsOfBesselXiIntegrable
import Definitions.hex_d0.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaCutoffLimit
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_d8.hex_53.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselNormSqEqConstMulArchPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.BesselNorm
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.JCTx2

theorem GlobalTheory.BesselNorm.beta_self_eq {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [FiniteDimensional ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
    (D : RealPlaceData k r Wp Wq) (F : B.Mat k r → (Wq →L[ℂ] Wp)) {A : ℝ} (hF : InCC A 4 F) :
    beta D F F = (((B.normSq D F).toReal : ℝ) : ℂ) := by sorry
