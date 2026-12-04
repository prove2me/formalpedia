-- Prove2me | Theorems.hex_c0.hex_f6.Thm_Formalism_L2_G_Cmp_tens_span
-- name    : Formalism.L2.G.Cmp.tens_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:47:21.139536+00:00
-- url     : https://prove2.me/theorems/c0f6e398-1b66-5096-8c89-7f580071c229
-- title:
--   Cmp: tens span
-- statement:
--   The Cmp construction uses the tens span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/ProdMemSpan.lean#L43-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/ProdMemSpan.lean#L43-L59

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

theorem Formalism.L2.G.Cmp.tens_span {O Y ι : Type} [CommRing O] [CommRing Y] [Algebra O Y] [Fintype ι] {X : ι → Type}
    [∀ i, AddCommGroup (X i)] [∀ i, Module O (X i)] (φ : ∀ i, X i →ₗ[O] Y) (M : ∀ i, Submodule O (X i))
    (R : ∀ i, X i → Prop) (h : ∀ i, M i ≤ Submodule.span O {x | x ∈ M i ∧ R i x}) (F : ∀ i, X i)
    (hF : ∀ i, F i ∈ M i) :
    ∏ i, φ i (F i) ∈
      Submodule.span O {y | ∃ F' : ∀ i, X i, (∀ i, F' i ∈ M i ∧ R i (F' i)) ∧ y = ∏ i, φ i (F' i)} := by sorry
