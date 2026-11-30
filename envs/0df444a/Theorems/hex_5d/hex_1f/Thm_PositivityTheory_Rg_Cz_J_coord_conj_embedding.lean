-- Prove2me | Theorems.hex_5d.hex_1f.Thm_PositivityTheory_Rg_Cz_J_coord_conj_embedding
-- name    : PositivityTheory.Rg.Cz.J.coord_conj_embedding
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:38:23.560735+00:00
-- url     : https://prove2.me/theorems/5d1f0a8c-5670-5c72-b135-30ff095c4ad2
-- title:
--   J: coord conj embedding
-- statement:
--   The J construction uses the coord conj embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/EmbeddingConjugation/CoordConjEmbedding.lean#L23-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/EmbeddingConjugation/CoordConjEmbedding.lean#L23-L40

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

theorem PositivityTheory.Rg.Cz.J.coord_conj_embedding [IsTotallyComplex E] (w : InfinitePlace E) (c : Cinf E) :
    coord (ComplexEmbedding.conjugate w.embedding) c = starRingEnd ℂ (c w) := by sorry
