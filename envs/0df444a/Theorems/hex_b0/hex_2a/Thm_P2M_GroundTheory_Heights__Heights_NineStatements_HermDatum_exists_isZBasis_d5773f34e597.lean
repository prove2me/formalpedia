-- Prove2me | Theorems.hex_b0.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_exists_isZBasis_d5773f34e597
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_exists_isZBasis_d5773f34e597
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T21:30:03.79052+00:00
-- url     : https://prove2.me/theorems/b02afd80-4a3a-5876-9ca0-2ad594185c38
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Herm Datum exists is ZBasis d5773f34e597: P2 M Ground Theory Heights  Heights Nine Statements Herm Datum exists is ZBasis d5773f34e597
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Herm Datum exists is ZBasis d5773f34e597 construction uses the P2 M Ground Theory Heights  Heights Nine Statements Herm Datum exists is ZBasis d5773f34e597 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/LinearIndependentReal.lean#L120-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/LinearIndependentReal.lean#L120-L138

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

theorem P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_exists_isZBasis_d5773f34e597 (A : HermDatum Em Ψ N j) {I : Submodule (𝓞 Em) (Fin N → Em)}
    (hI : I ≤ A.L) : ∃ m, ∃ b : Fin m → Fin N → Em, IsZBasis I b := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«HermDatum».«exists_isZBasis» := P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_exists_isZBasis_d5773f34e597
