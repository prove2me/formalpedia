-- Prove2me | Theorems.hex_ab.hex_80.Thm_Formalism_MainNotions_G_LatticeSystems_fn_prod_mem
-- name    : Formalism.MainNotions.G.LatticeSystems.fn_prod_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T06:09:48.531631+00:00
-- url     : https://prove2.me/theorems/ab80fefd-5f45-4009-bbef-8e828354b071
-- title:
--   Lattice Systems: fn prod mem
-- statement:
--   The Lattice Systems construction uses the fn prod mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L2247-L2257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L2247-L2257

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable {p : ℕ}

theorem Formalism.MainNotions.G.LatticeSystems.fn_prod_mem {R A ι : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] (s : Finset ι)
    (N : ι → Submodule R A) (a : ι → A) (h : ∀ i ∈ s, a i ∈ N i) : ∏ i ∈ s, a i ∈ ∏ i ∈ s, N i := by sorry
