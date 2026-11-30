-- Prove2me | Theorems.hex_70.hex_07.Thm_Formalism_MainNotions_BridgeLemma_family_separation_bound_of_norms
-- name    : Formalism.MainNotions.BridgeLemma.family_separation_bound_of_norms
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:48:36.515125+00:00
-- url     : https://prove2.me/theorems/700712fe-8f72-58a9-a59a-a90ce88d9364
-- title:
--   Bridge Lemma: family separation bound of norms
-- statement:
--   The Bridge Lemma construction uses the family separation bound of norms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilySeparationBoundOfNorms.lean#L664-L679
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilySeparationBoundOfNorms.lean#L664-L679

import Definitions.hex_9c.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyExponentOfFormalDegree
import Definitions.hex_eb.hex_f6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CriticalLevelLowOfRefined
import Definitions.hex_3a.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaFactorisation
import Definitions.hex_6b.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmRingIdempotentUnitRatioIdentity
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_df.hex_9a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBoundOfNorms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset
open scoped nonZeroDivisors NumberField

theorem Formalism.MainNotions.BridgeLemma.family_separation_bound_of_norms (CA c5 C4 C0 cT : ℝ) (hCA : 1 ≤ CA) (hcT : 0 < cT) :
    ∃ Cl0 : ℝ, ∀ {eps : ℝ} (Fm : FamP eps) (Cg cb Cu CT : ℝ), Cl0 ≤ sCl Fm →
      (∀ x (i : Fm.Ix x), SzfNormDD (Fm.D x i) ∧ SzfNormG (Fm.D x i)) →
      LocalBesselAndTopKernel.FamilyBesselBoundFirstPart Fm C0 Cg cb Cu cT CT → LocalBesselAndTopKernel.SchurOrthogonalityRealPlace Fm C0 Cg cb Cu cT CT C4 →
      LocalBesselAndTopKernel.FamilyLocalBesselBoundWithCharacter Fm C0 Cg cb Cu cT CT c5 CA := by sorry
