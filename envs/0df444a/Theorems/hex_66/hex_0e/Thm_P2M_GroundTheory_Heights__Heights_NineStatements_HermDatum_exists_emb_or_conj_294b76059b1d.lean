-- Prove2me | Theorems.hex_66.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_exists_emb_or_conj_294b76059b1d
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_exists_emb_or_conj_294b76059b1d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T21:30:03.931547+00:00
-- url     : https://prove2.me/theorems/660e0e40-c1a8-5f27-bdf7-70efc55502dc
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Herm Datum exists emb or conj 294b76059b1d: P2 M Ground Theory Heights  Heights Nine Statements Herm Datum exists emb or conj 294b76059b1d
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Herm Datum exists emb or conj 294b76059b1d construction uses the P2 M Ground Theory Heights  Heights Nine Statements Herm Datum exists emb or conj 294b76059b1d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/LinearIndependentReal.lean#L13-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/LinearIndependentReal.lean#L13-L25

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

theorem P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_exists_emb_or_conj_294b76059b1d (A : HermDatum Em Ψ N j) (σ : Em →+* ℂ) :
    ∃ τ, A.emb τ = σ ∨ (starRingEnd ℂ).comp (A.emb τ) = σ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«HermDatum».«exists_emb_or_conj» := P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_exists_emb_or_conj_294b76059b1d
