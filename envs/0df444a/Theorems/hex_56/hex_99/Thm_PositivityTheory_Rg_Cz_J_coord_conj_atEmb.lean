-- Prove2me | Theorems.hex_56.hex_99.Thm_PositivityTheory_Rg_Cz_J_coord_conj_atEmb
-- name    : PositivityTheory.Rg.Cz.J.coord_conj_atEmb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:37:21.713382+00:00
-- url     : https://prove2.me/theorems/5699ab0a-3356-55a2-9b20-e841f81fd6bb
-- title:
--   J: coord conj at Emb
-- statement:
--   The J construction uses the coord conj at Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/TensorFormCoordinates/CoordConjAtEmb.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/TensorFormCoordinates/CoordConjAtEmb.lean#L20-L24

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_d1.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousConjFin
import Definitions.hex_e2.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_TensorFormCoordinates_CoordConjAtEmb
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
variable {E : Type} [Field E]

theorem PositivityTheory.Rg.Cz.J.coord_conj_atEmb [IsTotallyComplex E] (τ : E →+* ℂ) (z : ℂ) :
    coord (ComplexEmbedding.conjugate τ) (atEmb τ z) = starRingEnd ℂ z := by sorry
