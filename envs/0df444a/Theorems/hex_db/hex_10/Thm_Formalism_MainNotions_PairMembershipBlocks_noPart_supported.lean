-- Prove2me | Theorems.hex_db.hex_10.Thm_Formalism_MainNotions_PairMembershipBlocks_noPart_supported
-- name    : Formalism.MainNotions.PairMembershipBlocks.noPart_supported
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:17:33.365313+00:00
-- url     : https://prove2.me/theorems/db10dec8-90e8-5fc3-90a0-cb26f675c4c2
-- title:
--   Pair Membership Blocks: no Part supported
-- statement:
--   The Pair Membership Blocks construction uses the no Part supported property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/RenameMemSupported.lean#L57-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/RenameMemSupported.lean#L57-L65

import Definitions.hex_63.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_TensZeroRight
import Definitions.hex_2e.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembVB
import Definitions.hex_52.hex_d0.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_FrameZeroLe
import Definitions.hex_04.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_RenameMemSupported
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory
variable (p : ℕ) {n' m r K : ℕ} [NeZero n'] (O : Type) [CommRing O] [IsDomain O] (hk : m + 1 = r + K) (F : Frames n' r)

theorem Formalism.MainNotions.PairMembershipBlocks.noPart_supported (j : ℤ) (G : MvPolynomial (ℤ × Fin K) O) :
    rename (castV hk) (phSeg O K p F j (nmEmb O r K G)) ∈ supported O {v : TV n' (m + 1) | r ≤ v.2.val} := by sorry
