-- Prove2me | Theorems.hex_92.hex_d1.Thm_P2M_RH_PositivityTheory_Rg_Cz_J_coord_embedding_a66214fd911666bb
-- name    : P2M_RH_PositivityTheory_Rg_Cz_J_coord_embedding_a66214fd911666bb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:38:23.394987+00:00
-- url     : https://prove2.me/theorems/92d107a8-9a74-5475-9a2b-90af3c82f569
-- title:
--   P2 M RH Positivity Theory Rg Cz J coord embedding a66214fd911666bb: P2 M RH Positivity Theory Rg Cz J coord embedding a66214fd911666bb
-- statement:
--   The P2 M RH Positivity Theory Rg Cz J coord embedding a66214fd911666bb construction uses the P2 M RH Positivity Theory Rg Cz J coord embedding a66214fd911666bb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/EmbeddingConjugation/CoordConjEmbedding.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/EmbeddingConjugation/CoordConjEmbedding.lean#L20-L21

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_a0.hex_24.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_EmbeddingConjugation_CoordConjEmbedding
import Theorems.hex_a6.hex_26.Thm_GlobalTheory_RootEx_Model_coord_embedding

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

theorem P2M_RH_PositivityTheory_Rg_Cz_J_coord_embedding_a66214fd911666bb (w : InfinitePlace E) (c : Cinf E) : coord w.embedding c = c w := by sorry

alias «PositivityTheory».«Rg».«Cz».«J».«coord_embedding» := P2M_RH_PositivityTheory_Rg_Cz_J_coord_embedding_a66214fd911666bb
