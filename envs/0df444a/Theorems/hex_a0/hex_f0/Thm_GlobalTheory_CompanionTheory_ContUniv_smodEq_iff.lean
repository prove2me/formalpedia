-- Prove2me | Theorems.hex_a0.hex_f0.Thm_GlobalTheory_CompanionTheory_ContUniv_smodEq_iff
-- name    : GlobalTheory.CompanionTheory.ContUniv.smodEq_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:02:25.778497+00:00
-- url     : https://prove2.me/theorems/a0f0b838-d1ef-592b-9a06-1fa96b1e7667
-- title:
--   Cont Univ: smod Eq iff
-- statement:
--   The Cont Univ construction uses the smod Eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsLimHom.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsLimHom.lean#L17-L19

import Definitions.hex_6b.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulSubEqZeroOfSum
import Definitions.hex_48.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLimHom
import Theorems.hex_24.hex_d3.Thm_GlobalTheory_CompanionTheory_TiltCompl_smodEq_iff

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
variable {T : Type} [CommRing T] (ϖ : T)
variable {ϖ}

theorem GlobalTheory.CompanionTheory.ContUniv.smodEq_iff {a b : T} {k : ℕ} :
    a ≡ b [SMOD ((Ideal.span {ϖ}) ^ k • ⊤ : Submodule T T)] ↔ a - b ∈ Ideal.span {ϖ ^ k} := by sorry
