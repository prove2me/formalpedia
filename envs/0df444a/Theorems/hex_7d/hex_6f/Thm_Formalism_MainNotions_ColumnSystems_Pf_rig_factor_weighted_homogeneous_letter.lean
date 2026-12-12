-- Prove2me | Theorems.hex_7d.hex_6f.Thm_Formalism_MainNotions_ColumnSystems_Pf_rig_factor_weighted_homogeneous_letter
-- name    : Formalism.MainNotions.ColumnSystems.Pf.rig_factor_weighted_homogeneous_letter
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:54:32.713637+00:00
-- url     : https://prove2.me/theorems/7d6f2425-a218-5504-b0ac-150636255984
-- title:
--   Pf: rig factor weighted homogeneous letter
-- statement:
--   The Pf construction uses the rig factor weighted homogeneous letter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/RigFactorWeightedHomogeneousLetter.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/RigFactorWeightedHomogeneousLetter.lean#L29-L33

import Definitions.hex_29.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColumnWordMemPolynomialsOfDegree
import Definitions.hex_50.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RigFactorWeightedHomogeneousLetter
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
attribute [local instance] ColSys.fin
variable {C0 Cde CE1 CE2 mu E : ℝ} {X : Loc} [NeZero X.m] [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Algebra (WF X.p X.n') O] {β : GlobalTheory X} {L : LvDat C0 CE1 CE2 mu X β}
  {G : ∀ j, MvPolynomial (Fin (2 * segS X.TT j + 1) × Fin X.m) (KK O)}

theorem Formalism.MainNotions.ColumnSystems.Pf.rig_factor_weighted_homogeneous_letter (L : LvDat C0 CE1 CE2 mu X β) (a0 : Fin (numSeg X.TT) → ℕ) (j0 : Fin (numSeg X.TT)) (l : X.TT × Bool) :
    IsWeightedHomogeneous (wL X l) (l2sR O L a0 j0)
      ((∑ j, L.jp j * dgH (topEnd X j) l) + multideg (rig L a0 j0) l) := by sorry
