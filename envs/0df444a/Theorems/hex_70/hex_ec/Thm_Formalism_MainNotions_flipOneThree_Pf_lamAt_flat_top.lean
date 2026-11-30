-- Prove2me | Theorems.hex_70.hex_ec.Thm_Formalism_MainNotions_flipOneThree_Pf_lamAt_flat_top
-- name    : Formalism.MainNotions.flipOneThree.Pf.lamAt_flat_top
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:00:32.958354+00:00
-- url     : https://prove2.me/theorems/70ec244c-f52a-51e5-b636-f6d3de472161
-- title:
--   Pf: lam At flat top
-- statement:
--   The Pf construction uses the lam At flat top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FunctorComparisonOfSingleWeight.lean#L16-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FunctorComparisonOfSingleWeight.lean#L16-L37

import Definitions.hex_32.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ProdSmulPowT
import Definitions.hex_39.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SingleWeightLatticeComparison
import Definitions.hex_c0.hex_ce.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_OneMemDualWeyl
import Definitions.hex_3b.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorizationBoundMonoLattices
import Definitions.hex_62.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FunctorComparisonOfSingleWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial

theorem Formalism.MainNotions.flipOneThree.Pf.lamAt_flat_top {n' : ℕ} (m : ℕ) (hm : 1 ≤ m) {TT : Finset (Fin n')} (al be : TT → ℕ) (s : TT) :
    lamAt (flatW m al be) s.val =
      wtPQ m (if Even s.val.val then al s else be s) (if Even s.val.val then be s else al s) := by sorry
