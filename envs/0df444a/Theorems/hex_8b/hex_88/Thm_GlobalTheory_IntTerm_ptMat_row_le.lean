-- Prove2me | Theorems.hex_8b.hex_88.Thm_GlobalTheory_IntTerm_ptMat_row_le
-- name    : GlobalTheory.IntTerm.ptMat_row_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:14:40.481978+00:00
-- url     : https://prove2.me/theorems/8b88b626-d975-54c1-befc-bf50729532f5
-- title:
--   Int Term: pt Mat row le
-- statement:
--   The Int Term construction uses the pt Mat row le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PtMatInjective.lean#L93-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PtMatInjective.lean#L93-L109

import Mathlib
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Definitions.hex_fc.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtMatInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob Formalism.MainNotions.S
open GlobalTheory GlobalTheory.IntTerm
variable {E : Type} [Field E]

theorem GlobalTheory.IntTerm.ptMat_row_le {m : ℕ} {w w' : Point E m} {l u l' u' : Matrix (Fin m) (Fin m) E} (hl : IsLo l) (hu : IsUp u)
    (hl' : IsLo l') (hu' : IsUp u') (e : l * ptMat w * u = l' * ptMat w' * u') {a c c' : Fin m}
    (h1 : ptMat w a c ≠ 0) (h2 : ∀ k, k ≠ a → ptMat w k c = 0) (h3 : ∀ b, b ≠ c' → ptMat w' a b = 0) :
    c' ≤ c ∧ (c' = c → ptMat w a c = ptMat w' a c') := by sorry
