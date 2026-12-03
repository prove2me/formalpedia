-- Prove2me | Theorems.hex_a7.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_exists_isZBasis_of_le_f4f196d58c71
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_exists_isZBasis_of_le_f4f196d58c71
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T00:44:47.211444+00:00
-- url     : https://prove2.me/theorems/a77cc99d-9fda-5b0d-a5b0-b5e41da8da14
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements exists is ZBasis of le f4f196d58c71: P2 M Ground Theory Heights  Heights Nine Statements exists is ZBasis of le f4f196d58c71
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements exists is ZBasis of le f4f196d58c71 construction uses the P2 M Ground Theory Heights  Heights Nine Statements exists is ZBasis of le f4f196d58c71 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/ExistsIsZBasisOfLe.lean#L13-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/ExistsIsZBasisOfLe.lean#L13-L29

import Mathlib
import Definitions.hex_3c.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ImportsBis
import Definitions.hex_7f.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CardZBasisEqMulFinrank
import Definitions.hex_de.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ExistsIsZBasisOfLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree Module
open scoped Matrix

theorem P2M_GroundTheory_Heights__Heights_NineStatements_exists_isZBasis_of_le_f4f196d58c71 {Em : Type} [Field Em] [NumberField Em] {N : ℕ}
    {I L : Submodule (𝓞 Em) (Fin N → Em)} (hIL : I ≤ L) (hfg : (L.restrictScalars ℤ).FG) :
    ∃ m, ∃ b : Fin m → Fin N → Em, IsZBasis I b := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«exists_isZBasis_of_le» := P2M_GroundTheory_Heights__Heights_NineStatements_exists_isZBasis_of_le_f4f196d58c71
