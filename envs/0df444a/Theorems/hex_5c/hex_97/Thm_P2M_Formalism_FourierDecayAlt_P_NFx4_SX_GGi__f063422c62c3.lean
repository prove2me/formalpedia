-- Prove2me | Theorems.hex_5c.hex_97.Thm_P2M_Formalism_FourierDecayAlt_P_NFx4_SX_GGi__f063422c62c3
-- name    : P2M_Formalism_FourierDecayAlt_P_NFx4_SX_GGi__f063422c62c3
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:59:53.973057+00:00
-- url     : https://prove2.me/theorems/5c97fac0-0016-54bb-9bd0-37420b4ebcf4
-- title:
--   P2 M Formalism Fourier Decay Alt P NFx4 SX GGi  f063422c62c3: P2 M Formalism Fourier Decay Alt P NFx4 SX GGi  f063422c62c3
-- statement:
--   The P2 M Formalism Fourier Decay Alt P NFx4 SX GGi  f063422c62c3 construction uses the P2 M Formalism Fourier Decay Alt P NFx4 SX GGi  f063422c62c3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L2495-L2495
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L2495-L2495

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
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
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : R.LevelData A r)

theorem P2M_Formalism_FourierDecayAlt_P_NFx4_SX_GGi__f063422c62c3 (X : A) : L.GG * (L.GGi * X) = X := by sorry

alias «Formalism».«FourierDecayAlt».«P».«NFx4».«SX».«GGi'» := P2M_Formalism_FourierDecayAlt_P_NFx4_SX_GGi__f063422c62c3
