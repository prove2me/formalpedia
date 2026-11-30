-- Prove2me | Theorems.hex_cc.hex_92.Thm_GlobalTheory_T_piola_identity_adjugate_divergence_free
-- name    : GlobalTheory.T.piola_identity_adjugate_divergence_free
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:30:27.25756+00:00
-- url     : https://prove2.me/theorems/cc92a87d-ec2d-4805-974d-0935f01232c9
-- title:
--   T: piola identity adjugate divergence free
-- statement:
--   The T construction uses the piola identity adjugate divergence free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PiolaIdentityAdjugateDivergenceFreeStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PiolaIdentityAdjugateDivergenceFreeStatement.lean#L6-L7

import Mathlib
import Definitions.hex_ce.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiolaIdentityAdjugateDivergenceFree
import Mathlib
import Definitions.hex_2e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiolaIdentityAdjugateDivergenceFreeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.piola_identity_adjugate_divergence_free : ∀ {K R : Type} [CommRing K] [CommRing R] [Algebra K R] {ι : Type} [Fintype ι] [DecidableEq ι] (δ : ι → Derivation K R R) (M : Matrix ι ι R), (∀ h i j, δ h (M i j) = δ i (M h j)) → ∀ j, ∑ i, δ i (M.adjugate j i) = 0 := by sorry
