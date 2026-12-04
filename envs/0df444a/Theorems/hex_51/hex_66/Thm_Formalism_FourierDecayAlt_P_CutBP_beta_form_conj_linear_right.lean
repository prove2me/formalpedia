-- Prove2me | Theorems.hex_51.hex_66.Thm_Formalism_FourierDecayAlt_P_CutBP_beta_form_conj_linear_right
-- name    : Formalism.FourierDecayAlt.P.CutBP.beta_form_conj_linear_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:44:56.191001+00:00
-- url     : https://prove2.me/theorems/51664902-b527-5b0d-9b44-3475fdf3e2b3
-- title:
--   Cut BP: beta form conj linear right
-- statement:
--   The Cut BP construction uses the beta form conj linear right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFIdPolPair.lean#L83-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFIdPolPair.lean#L83-L87

import Definitions.hex_90.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPol
import Definitions.hex_3b.hex_f7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutFpmDecay
import Definitions.hex_69.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimBdPf
import Definitions.hex_60.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnergyReal
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
import Definitions.hex_9b.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasFDerivAtFsvOther
import Definitions.hex_17.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplySub
import Definitions.hex_ad.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPolPair
import Theorems.hex_96.hex_47.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_hX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutBP.beta_form_conj_linear_right (D : B.RealPlaceData k r Wp Wq) {A : ℝ} (hA : B.AB k r ≤ A) (a b : ℂ)
    {X Y Z : B.Mat k r → (Wq →L[ℂ] Wp)} (hX : B.InCC A 5 X) (hY : B.InCC A 5 Y) (hZ : B.InCC A 5 Z) :
    B.beta D Z (fun g => a • X g + b • Y g) = conj a * B.beta D Z X + conj b * B.beta D Z Y := by sorry
