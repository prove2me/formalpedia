-- Prove2me | Theorems.hex_89.hex_6f.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_comm_zero
-- name    : Formalism.FourierDecayAlt.P.NFx4.SX.comm_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:48:14.632965+00:00
-- url     : https://prove2.me/theorems/896fbeb6-4946-5ec3-af62-7607817bfce9
-- title:
--   SX: comm zero
-- statement:
--   The SX construction uses the comm zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L2413-L2425
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L2413-L2425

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

theorem Formalism.FourierDecayAlt.P.NFx4.SX.comm_zero (hS : Wd.IsStart d.QQ (M.qC P)) (σ ρ : M.Ty P) (u v : ℂ) :
    Pj d.κ σ * (d.QQ u 1 0 * d.QQ v 1 0 - d.QQ v 1 0 * d.QQ u 1 0) * Pj d.κ ρ = 0 ∨ u - v = 1 := by sorry
