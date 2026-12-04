-- Prove2me | Theorems.hex_a3.hex_6a.Thm_GlobalTheory_CompanionTheory_ContUniv_mem_span_of_pow_mem
-- name    : GlobalTheory.CompanionTheory.ContUniv.mem_span_of_pow_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:49:42.221479+00:00
-- url     : https://prove2.me/theorems/a36a1cca-c3b9-5a40-b57d-82360be637c2
-- title:
--   Cont Univ: mem span of pow mem
-- statement:
--   The Cont Univ construction uses the mem span of pow mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SharpEpsilonRootIdempotentSum.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SharpEpsilonRootIdempotentSum.lean#L19-L26

import Definitions.hex_48.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLimHom
import Definitions.hex_da.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SharpEpsilonRootIdempotentSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContUniv
variable {l : ℕ} {R : Type} [CommRing R] (φ : R →+* R)

theorem GlobalTheory.CompanionTheory.ContUniv.mem_span_of_pow_mem (hφ : ∀ x, φ x = x ^ l) (hb : Function.Bijective φ) {x p : R}
    (N : ℕ) (h : x ^ l ^ N ∈ Ideal.span {p ^ l ^ N}) : x ∈ Ideal.span {p} := by sorry
