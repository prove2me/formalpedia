-- Prove2me | Theorems.hex_76.hex_e8.Thm_Formalism_FourierDecayAlt_P_NFx4_peel
-- name    : Formalism.FourierDecayAlt.P.NFx4.peel
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T05:26:10.169159+00:00
-- url     : https://prove2.me/theorems/76e84762-08dd-46e9-9be3-0f4a0d9ce155
-- title:
--   NFx4: peel
-- statement:
--   The NFx4 construction uses the peel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L632-L662
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L632-L662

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
noncomputable section
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.Qx2 Formalism.FourierDecayAlt.P.Qx5
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)} {D : Set (Mx k r)}
  (z z' : Fin (2 * r + k + 1) → ℂ)

theorem Formalism.FourierDecayAlt.P.NFx4.peel (hD : IsOpen D) {F : Mx k r → E} (hF : SmoothLev k r i D F) {g : Mx k r} (hg : g ∈ Glev k r i ∩ D)
    (Y ζ0 : ℂ) :
    tL k r z z' i Y 1 0 (fun y => (zetaL k r z z' i y - ζ0) • F y) g =
        (zetaL k r z z' i g - ζ0) • tL k r z z' i Y 1 0 F g - tL k r z z' i Y 1 1 F g ∧
    tL k r z z' i Y 1 1 (fun y => (zetaL k r z z' i y - ζ0) • F y) g =
        (zetaL k r z z' i g - ζ0) • tL k r z z' i Y 1 1 F g ∧
    tL k r z z' i Y 0 1 (fun y => (zetaL k r z z' i y - ζ0) • F y) g =
        (zetaL k r z z' i g - ζ0) • tL k r z z' i Y 0 1 F g ∧
    tL k r z z' i Y 0 1 (fun y => (star (zetaL k r z z' i y) - star ζ0) • F y) g =
        (star (zetaL k r z z' i g) - star ζ0) • tL k r z z' i Y 0 1 F g + tL k r z z' i Y 1 1 F g ∧
    tL k r z z' i Y 1 0 (fun y => (star (zetaL k r z z' i y) - star ζ0) • F y) g =
        (star (zetaL k r z z' i g) - star ζ0) • tL k r z z' i Y 1 0 F g ∧
    tL k r z z' i Y 1 1 (fun y => (star (zetaL k r z z' i y) - star ζ0) • F y) g =
        (star (zetaL k r z z' i g) - star ζ0) • tL k r z z' i Y 1 1 F g := by sorry
