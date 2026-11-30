-- Prove2me | Theorems.hex_84.hex_75.Thm_PositivityTheory_Rg_Cz_WallAlgP_outer
-- name    : PositivityTheory.Rg.Cz.WallAlgP.outer
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T05:49:13.890632+00:00
-- url     : https://prove2.me/theorems/847528c8-cbf1-4ac2-b133-14410e2309bf
-- title:
--   Wall Alg P: outer
-- statement:
--   The Wall Alg P construction uses the outer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/TensorRelationsGL/PWallAlgA.lean#L168-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/TensorRelationsGL/PWallAlgA.lean#L168-L214

import Definitions.hex_f3.hex_33.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_LiftCommEAt
import Definitions.hex_15.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PWallAlgA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.REAL Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz
open PositivityTheory.Rg.Cz.WallAlgP
variable {n : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]

theorem PositivityTheory.Rg.Cz.WallAlgP.outer {m k : ℕ} (hk : k < m) (X : Submodule ℂ (TV n M (Fin m))) (hP : ∀ σ, ∀ ξ ∈ X, pm σ ξ ∈ X)
    (h0 : ∀ ξ ∈ X, alt (firstG m (k + 1)) ξ = 0) (ξ) (hξ : ξ ∈ X) (i : Fin m) (hi : k ≤ (i : ℕ)) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin m => (j : ℕ) < k), pm (Equiv.swap j i) (alt (firstG m k) ξ) =
      alt (firstG m k) ξ := by sorry
