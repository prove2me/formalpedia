-- Prove2me | Theorems.hex_5d.hex_a1.Thm_Formalism_L2_G_Cmp_prod_mem_span
-- name    : Formalism.L2.G.Cmp.prod_mem_span
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T08:21:42.440712+00:00
-- url     : https://prove2.me/theorems/5da15ceb-5563-58f1-9837-4f6c531f322e
-- title:
--   Cmp: prod mem span
-- statement:
--   The Cmp construction uses the prod mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/ProdMemSpan.lean#L14-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/ProdMemSpan.lean#L14-L41

import Definitions.hex_80.hex_4f.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOf
import Definitions.hex_97.hex_f1.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_DeterminantTwistRowActionMem
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_2d.hex_1c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDlatLemmas
import Definitions.hex_b3.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ProdMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems Formalism.L2.G.Model

theorem Formalism.L2.G.Cmp.prod_mem_span {O Y ι : Type} [CommRing O] [CommRing Y] [Algebra O Y] (t : Finset ι) (A : ι → Set Y) (x : ι → Y)
    (hx : ∀ i ∈ t, x i ∈ Submodule.span O (A i)) :
    ∏ i ∈ t, x i ∈ Submodule.span O {y | ∃ a : ι → Y, (∀ i ∈ t, a i ∈ A i) ∧ y = ∏ i ∈ t, a i} := by sorry
