-- Prove2me | Theorems.hex_b3.hex_65.Thm_Formalism_ELL_FormalGroupPointsTorsion_negz
-- name    : Formalism.ELL.FormalGroupPointsTorsion.negz
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T02:14:58.046464+00:00
-- url     : https://prove2.me/theorems/b36517a3-4454-42d3-bfc6-6d0358d55136
-- title:
--   Formal Group Points Torsion: negz
-- statement:
--   The Formal Group Points Torsion construction uses the negz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EllipticTorsion/EllipticTorsionProofs/FormalGroupPointsNoPrimeToPTorsion.lean#L87-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EllipticTorsion/EllipticTorsionProofs/FormalGroupPointsNoPrimeToPTorsion.lean#L87-L102

import Mathlib
import Definitions.hex_86.hex_d3.Def_Formalism_EllipticTorsion_FormalGroupPointsTorsionFree
import Definitions.hex_c5.hex_94.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_FormalGroupPointsNoPrimeToPTorsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
universe u
open Formalism Formalism.ELL Formalism.ELL.FormalGroupPointsTorsion
open WeierstrassCurve Polynomial
variable {K : Type u} [NormedField K] [IsUltrametricDist K]
variable {W : WeierstrassCurve K}

theorem Formalism.ELL.FormalGroupPointsTorsion.negz (hW : IntegralModel W) {x y : K} (h : W.toAffine.Equation x y) (hx : 1 < ‖x‖) :
    ‖x / W.toAffine.negY x y + x / y‖ ≤ ‖x / y‖ ^ 2 := by sorry
