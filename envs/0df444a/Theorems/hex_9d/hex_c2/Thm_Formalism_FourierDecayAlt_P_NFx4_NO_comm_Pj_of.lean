-- Prove2me | Theorems.hex_9d.hex_c2.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_comm_Pj_of
-- name    : Formalism.FourierDecayAlt.P.NFx4.NO.comm_Pj_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:24:51.091507+00:00
-- url     : https://prove2.me/theorems/9dc251e5-7f2b-4fd1-be4f-73c3eb9335a6
-- title:
--   NO: comm Pj of
-- statement:
--   The NO construction uses the comm Pj of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L1157-L1158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L1157-L1158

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

theorem Formalism.FourierDecayAlt.P.NFx4.NO.comm_Pj_of {a : A} (h : ∀ f : M.Ty P → ℂ, Commute (d.κ f) a) (ρ : M.Ty P) : Pj d ρ * a = a * Pj d ρ := by sorry
