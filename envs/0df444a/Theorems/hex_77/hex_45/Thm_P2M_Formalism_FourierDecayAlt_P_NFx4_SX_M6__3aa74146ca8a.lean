-- Prove2me | Theorems.hex_77.hex_45.Thm_P2M_Formalism_FourierDecayAlt_P_NFx4_SX_M6__3aa74146ca8a
-- name    : P2M_Formalism_FourierDecayAlt_P_NFx4_SX_M6__3aa74146ca8a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:57:29.388327+00:00
-- url     : https://prove2.me/theorems/774580c9-6273-5c54-a566-0242dd26cc95
-- title:
--   P2 M Formalism Fourier Decay Alt P NFx4 SX M6  3aa74146ca8a: P2 M Formalism Fourier Decay Alt P NFx4 SX M6  3aa74146ca8a
-- statement:
--   The P2 M Formalism Fourier Decay Alt P NFx4 SX M6  3aa74146ca8a construction uses the P2 M Formalism Fourier Decay Alt P NFx4 SX M6  3aa74146ca8a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L2505-L2505
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L2505-L2505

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

theorem P2M_Formalism_FourierDecayAlt_P_NFx4_SX_M6__3aa74146ca8a : L.GG * (L.nab * (L.GG * (L.ζ * L.GGi))) = L.GG * (L.nab * L.ζ) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«NFx4».«SX».«M6'» := P2M_Formalism_FourierDecayAlt_P_NFx4_SX_M6__3aa74146ca8a
