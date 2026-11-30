-- Prove2me | Theorems.hex_ba.hex_11.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_diag_GxB
-- name    : Formalism.FourierDecayAlt.P.NFx4.NO.diag_GxB
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T05:26:49.050964+00:00
-- url     : https://prove2.me/theorems/ba117745-6b02-4e8a-b247-85ab8b761431
-- title:
--   NO: diag Gx B
-- statement:
--   The NO construction uses the diag Gx B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L1266-L1274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L1266-L1274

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

theorem Formalism.FourierDecayAlt.P.NFx4.NO.diag_GxB (hRel : d.Rel) (Y : ℂ) (ρ : M.Ty P) {B : A} (hB : ∀ f, Commute (d.κ f) B) :
    Pj d ρ * (d.L.GG * d.x Y * B) * Pj d ρ = M.xC P ρ Y • (d.L.GG * B * Pj d ρ) := by sorry
