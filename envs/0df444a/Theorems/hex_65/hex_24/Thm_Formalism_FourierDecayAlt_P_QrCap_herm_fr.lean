-- Prove2me | Theorems.hex_65.hex_24.Thm_Formalism_FourierDecayAlt_P_QrCap_herm_fr
-- name    : Formalism.FourierDecayAlt.P.QrCap.herm_fr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:57:58.377353+00:00
-- url     : https://prove2.me/theorems/6524bfe8-3b37-55e3-a5ec-ffac4c680057
-- title:
--   Qr Cap: herm fr
-- statement:
--   The Qr Cap construction uses the herm fr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SingleMulVecOne.lean#L58-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SingleMulVecOne.lean#L58-L65

import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_6a.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightUniqueness_UnitaryOfBlockWMem
import Definitions.hex_75.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SingleMulVecOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.QrCap
variable {k r : ℕ}
variable {z : Fin (2 * r + k + 1) → ℂ} {g : Mx k r}

theorem Formalism.FourierDecayAlt.P.QrCap.herm_fr (hgU : g ∈ UH (Hpk k r)) (v : Fin (2 * r + k + 1) → ℂ) (b : Fin k) :
    herm (Hpk k r) v (fr k r g b) = (g⁻¹ *ᵥ v) (wI k r b.castSucc) := by sorry
