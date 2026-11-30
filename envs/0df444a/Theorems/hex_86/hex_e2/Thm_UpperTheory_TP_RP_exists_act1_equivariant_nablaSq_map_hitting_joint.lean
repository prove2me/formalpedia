-- Prove2me | Theorems.hex_86.hex_e2.Thm_UpperTheory_TP_RP_exists_act1_equivariant_nablaSq_map_hitting_joint
-- name    : UpperTheory.TP.RP.exists_act1_equivariant_nablaSq_map_hitting_joint
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:23:14.004756+00:00
-- url     : https://prove2.me/theorems/86e2fbfd-6eed-5727-828f-70f788fc95d1
-- title:
--   RP: exists act1 equivariant nabla Sq map hitting joint
-- statement:
--   The RP construction uses the exists act1 equivariant nabla Sq map hitting joint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/ExponentialEntries/ExistsAct1EquivariantNablaSqMapHittingJoint.lean#L93-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/ExponentialEntries/ExistsAct1EquivariantNablaSqMapHittingJoint.lean#L93-L128

import Definitions.hex_ba.hex_c0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_ExponentialEntries_RightSub
import Definitions.hex_57.hex_bf.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_ExponentialEntries_ExistsAct1EquivariantNablaSqMapHittingJoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions UpperTheory.TP.RP

theorem UpperTheory.TP.RP.exists_act1_equivariant_nablaSq_map_hitting_joint :
    ∀ {n d : ℕ} (h : n ≤ d) (lam : DomWeight n) (c : ℤ) (μ : Fin n → ℕ), (∀ k, (μ k : ℤ) + c = lam.w k) →
      ∃ i : nablaSq ℂ n lam →ₗ[ℂ] PP n d, (∀ g x, i (GlobalTheory.Branching.sqRep ℂ n lam g x) = act1 c g (i x)) ∧ ∃ x₀, i x₀ = joint h μ := by sorry
