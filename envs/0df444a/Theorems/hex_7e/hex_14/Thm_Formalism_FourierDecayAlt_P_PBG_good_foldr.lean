-- Prove2me | Theorems.hex_7e.hex_14.Thm_Formalism_FourierDecayAlt_P_PBG_good_foldr
-- name    : Formalism.FourierDecayAlt.P.PBG.good_foldr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T01:58:11.097806+00:00
-- url     : https://prove2.me/theorems/7e148904-cdd7-45e7-a7a7-3b12ae2aa929
-- title:
--   PBG: good foldr
-- statement:
--   The PBG construction uses the good foldr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BaseIndexConstantInjective.lean#L40-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BaseIndexConstantInjective.lean#L40-L46

import Definitions.hex_cd.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGLet
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_94.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstExpansionIdentity
import Definitions.hex_c2.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondExpansionIdentity
import Definitions.hex_37.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BaseIndexConstantInjective
import Theorems.hex_43.hex_43.Thm_Formalism_FourierDecayAlt_P_Qx2_good_foldr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.Qx5 Formalism.FourierDecayAlt.P.Qx2
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Set (Q.Mx k r)}

theorem Formalism.FourierDecayAlt.P.PBG.good_foldr (hD : IsOpen D) :
    ∀ L : List ((Q.Mx k r → E) → Q.Mx k r → E), (∀ T ∈ L, Good k r 0 D T) →
      Good k r 0 D (fun f => L.foldr (fun T h => T h) f)
  := by sorry
