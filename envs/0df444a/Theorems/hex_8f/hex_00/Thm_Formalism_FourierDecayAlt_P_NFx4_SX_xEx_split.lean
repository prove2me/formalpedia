-- Prove2me | Theorems.hex_8f.hex_00.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_xEx_split
-- name    : Formalism.FourierDecayAlt.P.NFx4.SX.xEx_split
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:36:22.080942+00:00
-- url     : https://prove2.me/theorems/8f00e05b-448e-5c9b-9631-33842924e17a
-- title:
--   SX: x Ex split
-- statement:
--   The SX construction uses the x Ex split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L2184-L2186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L2184-L2186

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_c3.hex_4f.Thm_Formalism_FourierDecayAlt_P_Mx6_xEx_split

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]

theorem Formalism.FourierDecayAlt.P.NFx4.SX.xEx_split (l j : ℕ) (hj : j ∈ Icc 1 (P.k - 1)) (hjl : j ≠ l) (π : M.Ty P) (Y : ℂ) :
    M.xEx P {l} π Y = (Y + (M.rho P π j : ℂ)) * ∏ i ∈ ((Icc 1 (P.k - 1)).erase l).erase j, (Y + (M.rho P π i : ℂ)) := by sorry
