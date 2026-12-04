-- Prove2me | Theorems.hex_9d.hex_f3.Thm_Formalism_FourierDecayAlt_P_PBF_weight_annulus
-- name    : Formalism.FourierDecayAlt.P.PBF.weight_annulus
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T17:49:33.940053+00:00
-- url     : https://prove2.me/theorems/9df34d12-563a-5d4b-b3f1-2516336ad09b
-- title:
--   PBF: weight annulus
-- statement:
--   The PBF construction uses the weight annulus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ModuleFormEqRadialFormOne.lean#L97-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ModuleFormEqRadialFormOne.lean#L97-L142

import Definitions.hex_4f.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableOfDecay4
import Definitions.hex_33.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StandardPairingDecay
import Definitions.hex_0e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorVanishesBigCell
import Definitions.hex_df.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellInversePair
import Definitions.hex_5a.hex_96.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModuleFormEqRadialFormOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBF
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.JCx2
open scoped ENNReal NNReal Matrix
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.PBF.weight_annulus (k : ℕ) {T T' : ℝ} (hTT : 0 ≤ T * T') :
    let A : Set ℂ := {ζ | T * T' < Complex.normSq ζ ∧ Complex.normSq ζ < T * T' + 1}
    0 < (volume.withDensity (rbW k T T')) A ∧ (volume.withDensity (rbW k T T')) A < ∞ := by sorry
