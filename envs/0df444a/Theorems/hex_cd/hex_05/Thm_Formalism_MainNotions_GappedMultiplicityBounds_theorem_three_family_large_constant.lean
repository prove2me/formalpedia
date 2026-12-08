-- Prove2me | Theorems.hex_cd.hex_05.Thm_Formalism_MainNotions_GappedMultiplicityBounds_theorem_three_family_large_constant
-- name    : Formalism.MainNotions.GappedMultiplicityBounds.theorem_three_family_large_constant
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T06:11:09.469488+00:00
-- url     : https://prove2.me/theorems/cd0574af-761c-552b-965b-811f5b00df99
-- title:
--   Gapped Multiplicity Bounds: theorem three family large constant
-- statement:
--   The Gapped Multiplicity Bounds construction uses the theorem three family large constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TheoremThreeFamilyOfGappedMultiplicity.lean#L241-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TheoremThreeFamilyOfGappedMultiplicity.lean#L241-L274

import Definitions.hex_64.hex_73.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HCFdegRGap
import Definitions.hex_f9.hex_b8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiscreteSeriesExistence_LowKMultOneG
import Definitions.hex_1d.hex_9f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeFamilyOfGappedMultiplicity
import Theorems.hex_6c.hex_6c.Thm_Formalism_MainNotions_flipTwoThree_theorem_three_family_large_constant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Formalism Formalism.MainNotions Formalism.MainNotions.GappedMultiplicityBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.StandardLattice PI.UnitaryGroupMassFormula.HCFdegRGap

theorem Formalism.MainNotions.GappedMultiplicityBounds.theorem_three_family_large_constant {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (C3 : ℝ) (hC3 : 8192 ≤ C3) : StandardLattice.FamilyTheoremThree Fm C3 := by sorry
