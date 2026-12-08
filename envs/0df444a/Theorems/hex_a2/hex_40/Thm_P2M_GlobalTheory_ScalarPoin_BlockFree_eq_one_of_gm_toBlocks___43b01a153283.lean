-- Prove2me | Theorems.hex_a2.hex_40.Thm_P2M_GlobalTheory_ScalarPoin_BlockFree_eq_one_of_gm_toBlocks___43b01a153283
-- name    : P2M_GlobalTheory_ScalarPoin_BlockFree_eq_one_of_gm_toBlocks___43b01a153283
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T01:45:49.634607+00:00
-- url     : https://prove2.me/theorems/a2404f9d-5d9b-5bd2-99b4-fcef6be351e2
-- title:
--   P2 M Global Theory Scalar Poin Block Free eq one of gm to Blocks   43b01a153283: P2 M Global Theory Scalar Poin Block Free eq one of gm to Blocks   43b01a153283
-- statement:
--   The P2 M Global Theory Scalar Poin Block Free eq one of gm to Blocks   43b01a153283 construction uses the P2 M Global Theory Scalar Poin Block Free eq one of gm to Blocks   43b01a153283 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOneOfOrthonormalConjBlockUpperTriangular.lean#L9-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOneOfOrthonormalConjBlockUpperTriangular.lean#L9-L47

import Mathlib
import Definitions.hex_e3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QSPow
import Definitions.hex_7a.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DomainPointStabilizerTrivial
import Definitions.hex_2e.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOneOfOrthonormalConjBlockUpperTriangular
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst GlobalTheory.ScalarPoin
open GlobalTheory GlobalTheory.ScalarPoin GlobalTheory.ScalarPoin.BlockFree

theorem P2M_GlobalTheory_ScalarPoin_BlockFree_eq_one_of_gm_toBlocks___43b01a153283 : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r)
    (x0 : Frame X.Ψ r), IsOrth X x0 → ∀ γ ∈ X.Γ, (∀ τ, (KU.gm X x0 γ τ).toBlocks₁₂ = 0) → γ = 1 := by sorry

alias «GlobalTheory».«ScalarPoin».«BlockFree».«eq_one_of_gm_toBlocks₁₂» := P2M_GlobalTheory_ScalarPoin_BlockFree_eq_one_of_gm_toBlocks___43b01a153283
