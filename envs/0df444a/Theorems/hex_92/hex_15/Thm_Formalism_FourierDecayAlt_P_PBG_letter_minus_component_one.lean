-- Prove2me | Theorems.hex_92.hex_15.Thm_Formalism_FourierDecayAlt_P_PBG_letter_minus_component_one
-- name    : Formalism.FourierDecayAlt.P.PBG.letter_minus_component_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T02:00:00.699244+00:00
-- url     : https://prove2.me/theorems/92154106-b2e8-4d88-96d4-13d408c71d1b
-- title:
--   PBG: letter minus component one
-- statement:
--   The PBG construction uses the letter minus component one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BaseIndexConstantInjective.lean#L193-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BaseIndexConstantInjective.lean#L193-L201

import Definitions.hex_cd.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGLet
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_94.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstExpansionIdentity
import Definitions.hex_c2.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondExpansionIdentity
import Definitions.hex_37.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BaseIndexConstantInjective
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

theorem Formalism.FourierDecayAlt.P.PBG.letter_minus_component_one (z z' : Fin (2 * r + k + 1) → ℂ) (j : ℕ) (hj : j ≤ r) (hj1 : 1 ≤ j) (Y : ℝ) (f : Q.Mx k r → E)
    (g : Q.Mx k r) :
    Formalism.FourierDecayAlt.D.vLet k r z z' j hj (false, Y) 1 f g =
      (conj (Dmin k r z z' g ⟨j, by omega⟩))⁻¹ •
        C3.AAvop k r (j - 1) (by omega) ((Y : ℂ) - ((2 * r + k : ℕ) : ℂ) / 2) f g := by sorry
