-- Prove2me | Theorems.hex_d8.hex_77.Thm_PositivityTheory_Rg_Cz_J_sum_emb
-- name    : PositivityTheory.Rg.Cz.J.sum_emb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:38:28.437821+00:00
-- url     : https://prove2.me/theorems/d87763da-e87a-5734-bc3e-36836e8b8d87
-- title:
--   J: sum emb
-- statement:
--   The J construction uses the sum emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/EmbeddingConjugation/CoordConjEmbedding.lean#L42-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/EmbeddingConjugation/CoordConjEmbedding.lean#L42-L60

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_a0.hex_24.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_EmbeddingConjugation_CoordConjEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WigAlg Formalism.REAL
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz PositivityTheory.Rg.Cz.J
variable {E : Type} [Field E] [NumberField E]

theorem PositivityTheory.Rg.Cz.J.sum_emb [IsTotallyComplex E] {R : Type*} [AddCommMonoid R] (f : (E →+* ℂ) → R) :
    ∑ τ, f τ = ∑ w : InfinitePlace E, (f w.embedding + f (ComplexEmbedding.conjugate w.embedding)) := by sorry
