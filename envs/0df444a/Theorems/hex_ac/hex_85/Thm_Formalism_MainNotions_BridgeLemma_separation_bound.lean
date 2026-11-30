-- Prove2me | Theorems.hex_ac.hex_85.Thm_Formalism_MainNotions_BridgeLemma_separation_bound
-- name    : Formalism.MainNotions.BridgeLemma.separation_bound
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:00:42.986158+00:00
-- url     : https://prove2.me/theorems/ac85b830-27f5-548b-89a5-dcbd8ae90de4
-- title:
--   Bridge Lemma: separation bound
-- statement:
--   The Bridge Lemma construction uses the separation bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilySeparationBound.lean#L95-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilySeparationBound.lean#L95-L104

import Definitions.hex_df.hex_9a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBoundOfNorms
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
open scoped nonZeroDivisors NumberField

theorem Formalism.MainNotions.BridgeLemma.separation_bound (CA c5 C4 C0 cT : ℝ) (hCA : 1 ≤ CA) (hcT : 0 < cT) :
    ∃ K0 Cl0 : ℝ, ∀ (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu CT : ℝ),
      K0 ≤ D.R.k → Cl0 ≤ Cl → LocalBesselAndTopKernel.MassRatioTheoremTwo D large₂ C0 C' Cl Cg cb Cu cT CT C4 c5 CA := by sorry
