-- Prove2me | Theorems.hex_75.hex_ec.Thm_Formalism_MainNotions_ColumnSystems_Pf_leading_exponent_weighted_homog
-- name    : Formalism.MainNotions.ColumnSystems.Pf.leading_exponent_weighted_homog
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:13:17.857995+00:00
-- url     : https://prove2.me/theorems/75ec97aa-2c96-5d1c-9247-7fa1266d2445
-- title:
--   Pf: leading exponent weighted homog
-- statement:
--   The Pf construction uses the leading exponent weighted homog property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/BFTrueDeg.lean#L149-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/BFTrueDeg.lean#L149-L155

import Definitions.hex_96.hex_77.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_CoarseMultAt
import Definitions.hex_4e.hex_b2.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_WeightWLet
import Definitions.hex_eb.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_BFTrueDeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable (C0 CE1 CE2 : ℝ) (X : Loc) [NeZero X.m] (j : Fin (numSeg X.TT))

theorem Formalism.MainNotions.ColumnSystems.Pf.leading_exponent_weighted_homog (b : SegBlock (segS X.TT j) X.m) (ω' : BVar (2 * segS X.TT j + 1) X.m (X.seg C0 CE1 CE2 j).t → ℕ)
    (ωL : Fin (2 * segS X.TT j + 1 + 1) → ℕ) (hB : Balanced X.m (X.seg C0 CE1 CE2 j) ω' ωL) :
    IsWeightedHomogeneous ω' (monomial (mu0 C0 CE1 CE2 X j b) (1 : KK ℤ))
      (OmB X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (segAPlus X.TT X.aT j) b ω' ωL) := by sorry
