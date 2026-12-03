-- Prove2me | Theorems.hex_d7.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_finrank_eq_40cf84cefc3a
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_finrank_eq_40cf84cefc3a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T21:30:13.036075+00:00
-- url     : https://prove2.me/theorems/d72fdb69-cc84-5b8e-a7a6-da8cbcb33d0c
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Herm Datum finrank eq 40cf84cefc3a: P2 M Ground Theory Heights  Heights Nine Statements Herm Datum finrank eq 40cf84cefc3a
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Herm Datum finrank eq 40cf84cefc3a construction uses the P2 M Ground Theory Heights  Heights Nine Statements Herm Datum finrank eq 40cf84cefc3a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/LinearIndependentReal.lean#L27-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/LinearIndependentReal.lean#L27-L48

import Mathlib
import Definitions.hex_d6.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CocycleZeroMemInvariants
import Definitions.hex_85.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_LinearIndependentReal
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
open NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
variable {Em : Type} [Field Em] [NumberField Em] [IsCMField Em] {Ψ : Type} [Fintype Ψ] {N j : ℕ}

theorem P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_finrank_eq_40cf84cefc3a (A : HermDatum Em Ψ N j) : Module.finrank ℚ Em = 2 * Fintype.card Ψ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«HermDatum».«finrank_eq» := P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_finrank_eq_40cf84cefc3a
