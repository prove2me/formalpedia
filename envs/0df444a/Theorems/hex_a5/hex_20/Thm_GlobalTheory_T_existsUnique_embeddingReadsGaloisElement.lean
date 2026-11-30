-- Prove2me | Theorems.hex_a5.hex_20.Thm_GlobalTheory_T_existsUnique_embeddingReadsGaloisElement
-- name    : GlobalTheory.T.existsUnique_embeddingReadsGaloisElement
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:41:07.311496+00:00
-- url     : https://prove2.me/theorems/a5207345-28f6-5e51-904c-7803b1ef5c94
-- title:
--   T: exists Unique embedding Reads Galois Element
-- statement:
--   The T construction uses the exists Unique embedding Reads Galois Element property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsUniqueEmbeddingReadsGaloisElementStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsUniqueEmbeddingReadsGaloisElementStatement.lean#L9-L10

import Mathlib
import Definitions.hex_0d.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUniqueEmbeddingReadsGaloisElement
import Definitions.hex_39.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotDvdCondN
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_6a.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUniqueEmbeddingReadsGaloisElementStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.HTW GlobalTheory.HTW.Rec Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.FrobeniusOrbits
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.existsUnique_embeddingReadsGaloisElement : ∀ {R : Ranks} (H : Host R) {l : ℕ} [Fact l.Prime] (K LL : FinExt l) (c : H.E →+* ↥K.1) (κ : H.E →+* ↥LL.1) (τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1), ∃! g : R.GG, Reads H c κ τ g := by sorry
