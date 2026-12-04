-- Prove2me | Theorems.hex_99.hex_67.Thm_Formalism_MainNotions_TestSideCounting_fock_sum_right
-- name    : Formalism.MainNotions.TestSideCounting.fock_sum_right
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T15:05:41.366709+00:00
-- url     : https://prove2.me/theorems/9967fa09-e032-543b-a226-9ac3cc1bbf41
-- title:
--   Test Side Counting: fock sum right
-- statement:
--   The Test Side Counting construction uses the fock sum right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/FockSumRight.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/FockSumRight.lean#L12-L15

import Definitions.hex_84.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OneSidedLemma4Realisable
import Definitions.hex_7c.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FockSumRight
import Theorems.hex_ca.hex_36.Thm_Formalism_L2_G_Model_kapR_alg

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
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14
open Formalism.L2.G.Model (kapR kapR_alg)

theorem Formalism.MainNotions.TestSideCounting.fock_sum_right {R : Type} [CommRing R] {τ : Type} {ι : Type} (s : Finset ι) (F : MvPolynomial τ R)
    (G : ι → MvPolynomial τ R) : fock F (∑ q ∈ s, G q) = ∑ q ∈ s, fock F (G q) := by sorry
