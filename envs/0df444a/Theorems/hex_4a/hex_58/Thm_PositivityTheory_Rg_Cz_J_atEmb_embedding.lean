-- Prove2me | Theorems.hex_4a.hex_58.Thm_PositivityTheory_Rg_Cz_J_atEmb_embedding
-- name    : PositivityTheory.Rg.Cz.J.atEmb_embedding
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:39:06.303283+00:00
-- url     : https://prove2.me/theorems/4a58fb0b-805a-5b66-a009-057497a0e54a
-- title:
--   J: at Emb embedding
-- statement:
--   The J construction uses the at Emb embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/EmbeddingConjugation/CoordConjEmbedding.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/EmbeddingConjugation/CoordConjEmbedding.lean#L15-L16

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
omit [NumberField E]

theorem PositivityTheory.Rg.Cz.J.atEmb_embedding (w : InfinitePlace E) (z : ℂ) : atEmb w.embedding z = (Pi.single w z : Cinf E) := by sorry
