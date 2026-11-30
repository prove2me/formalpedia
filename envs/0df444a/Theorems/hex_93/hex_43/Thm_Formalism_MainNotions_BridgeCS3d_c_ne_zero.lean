-- Prove2me | Theorems.hex_93.hex_43.Thm_Formalism_MainNotions_BridgeCS3d_c_ne_zero
-- name    : Formalism.MainNotions.BridgeCS3d.c_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:04:27.969567+00:00
-- url     : https://prove2.me/theorems/9343ecb0-dca2-54a7-b9d2-3898118dd4a4
-- title:
--   Bridge CS3d: c ne zero
-- statement:
--   The Bridge CS3d construction uses the c ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FamilyDoubleCosetBesselBoundOfGap.lean#L44-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FamilyDoubleCosetBesselBoundOfGap.lean#L44-L56

import Definitions.hex_82.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselBoundFamilyOfDoubleCoset
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_00.hex_1a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FamilyDoubleCosetBesselBoundOfGap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCS3d
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.BridgeLemma₄

theorem Formalism.MainNotions.BridgeCS3d.c_ne_zero {D : D7} {Ch Cg Cq : ℝ} {L : LocBessel D.R.k D.R.rS} {lam0 μ : Fin (2 * D.R.rS + D.R.k + 1) → ℝ}
    {ka b κ : ℝ} (hN : NearbyChamberParameters D Ch Cg Cq L lam0 μ ka b κ) : L.c ≠ 0 := by sorry
