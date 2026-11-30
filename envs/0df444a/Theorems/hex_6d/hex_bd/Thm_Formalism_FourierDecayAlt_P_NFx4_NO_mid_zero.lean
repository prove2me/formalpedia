-- Prove2me | Theorems.hex_6d.hex_bd.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_mid_zero
-- name    : Formalism.FourierDecayAlt.P.NFx4.NO.mid_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:36:34.351889+00:00
-- url     : https://prove2.me/theorems/6dbd82b0-ad7a-5bbc-bcf0-e145257f41da
-- title:
--   NO: mid zero
-- statement:
--   The NO construction uses the mid zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L1216-L1218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L1216-L1218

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

theorem Formalism.FourierDecayAlt.P.NFx4.NO.mid_zero {ρ ρ' : M.Ty P} (hne : ρ' ≠ ρ) {B : A} (hB : ∀ f, Commute (d.κ f) B) :
    Pj d ρ' * B * Pj d ρ = 0 := by sorry
