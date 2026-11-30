-- Prove2me | Theorems.hex_8e.hex_59.Thm_PositivityTheory_Rg_Cz_WallAlgP_card_lowS
-- name    : PositivityTheory.Rg.Cz.WallAlgP.card_lowS
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T04:59:39.20137+00:00
-- url     : https://prove2.me/theorems/8e59c996-7597-43a6-9054-fe3cfb7145a4
-- title:
--   Wall Alg P: card low S
-- statement:
--   The Wall Alg P construction uses the card low S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/TensorRelationsGL/PWallAlgA.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/TensorRelationsGL/PWallAlgA.lean#L13-L15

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

theorem PositivityTheory.Rg.Cz.WallAlgP.card_lowS {m k : ℕ} (hk : k ≤ m) :
    (Finset.univ.filter fun j : Fin m => (j : ℕ) < k).card = k := by sorry
