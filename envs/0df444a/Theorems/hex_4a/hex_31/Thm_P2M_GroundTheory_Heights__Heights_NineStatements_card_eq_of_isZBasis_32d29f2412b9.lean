-- Prove2me | Theorems.hex_4a.hex_31.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_card_eq_of_isZBasis_32d29f2412b9
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_card_eq_of_isZBasis_32d29f2412b9
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T21:30:13.278766+00:00
-- url     : https://prove2.me/theorems/4a3197e0-6593-5b85-b044-1649d767a4d2
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements card eq of is ZBasis 32d29f2412b9: P2 M Ground Theory Heights  Heights Nine Statements card eq of is ZBasis 32d29f2412b9
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements card eq of is ZBasis 32d29f2412b9 construction uses the P2 M Ground Theory Heights  Heights Nine Statements card eq of is ZBasis 32d29f2412b9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/LinearIndependentReal.lean#L142-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/LinearIndependentReal.lean#L142-L181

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
omit [IsCMField Em]

theorem P2M_GroundTheory_Heights__Heights_NineStatements_card_eq_of_isZBasis_32d29f2412b9 {I : Submodule (𝓞 Em) (Fin N → Em)} {ρ : ℕ} {v : Fin ρ → Fin N → Em}
    (hv : IsNzFamily I ρ v) {m : ℕ} {b : Fin m → Fin N → Em} (hb : IsZBasis I b) :
    m = Module.finrank ℚ Em * ρ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«card_eq_of_isZBasis» := P2M_GroundTheory_Heights__Heights_NineStatements_card_eq_of_isZBasis_32d29f2412b9
