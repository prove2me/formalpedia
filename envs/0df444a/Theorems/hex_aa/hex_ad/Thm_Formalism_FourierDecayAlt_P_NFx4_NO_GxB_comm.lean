-- Prove2me | Theorems.hex_aa.hex_ad.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_GxB_comm
-- name    : Formalism.FourierDecayAlt.P.NFx4.NO.GxB_comm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:23:57.07105+00:00
-- url     : https://prove2.me/theorems/aaad7492-2be9-4f21-a327-cc0e4ef165b6
-- title:
--   NO: Gx B comm
-- statement:
--   The NO construction uses the Gx B comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L1220-L1222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L1220-L1222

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
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.NO
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] (d : Q.NFData P A)
variable {d}

theorem Formalism.FourierDecayAlt.P.NFx4.NO.GxB_comm (hRel : d.Rel) (Y : ℂ) {B : A} (hB : ∀ f, Commute (d.κ f) B) (f : M.Ty P → ℂ) :
    Commute (d.κ f) (d.L.GG * d.x Y * B) := by sorry
