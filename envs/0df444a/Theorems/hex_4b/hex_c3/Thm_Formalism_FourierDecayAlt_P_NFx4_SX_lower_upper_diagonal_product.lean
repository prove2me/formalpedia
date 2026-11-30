-- Prove2me | Theorems.hex_4b.hex_c3.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_lower_upper_diagonal_product
-- name    : Formalism.FourierDecayAlt.P.NFx4.SX.lower_upper_diagonal_product
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:58:35.319763+00:00
-- url     : https://prove2.me/theorems/4bc3cbff-b06b-5fbd-b607-744d144477a7
-- title:
--   SX: lower upper diagonal product
-- statement:
--   The SX construction uses the lower upper diagonal product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L2613-L2628
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L2613-L2628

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
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
variable {d : Q.NFData P A} (hd : Hyp d)
include hd

theorem Formalism.FourierDecayAlt.P.NFx4.SX.lower_upper_diagonal_product (u v : ℂ) : d.L.GG * d.x v * d.L.l0 v * (d.L.GG * d.x u * d.L.m0 u) =
    d.x v * d.x u * (d.L.GG * d.L.l0 v * d.L.GG * d.L.m0 u) := by sorry
