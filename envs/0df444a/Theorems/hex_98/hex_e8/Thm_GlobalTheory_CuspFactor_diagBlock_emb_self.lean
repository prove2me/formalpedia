-- Prove2me | Theorems.hex_98.hex_e8.Thm_GlobalTheory_CuspFactor_diagBlock_emb_self
-- name    : GlobalTheory.CuspFactor.diagBlock_emb_self
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:38:11.453132+00:00
-- url     : https://prove2.me/theorems/98e86e6a-3d96-5268-88ea-487c47ac6673
-- title:
--   Cusp Factor: diag Block emb self
-- statement:
--   The Cusp Factor construction uses the diag Block emb self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrrParIffCuspidalProduct.lean#L187-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrrParIffCuspidalProduct.lean#L187-L190

import Mathlib
import Definitions.hex_b2.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockProductIsomorphism
import Definitions.hex_59.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockEmbeddingFactors
import Definitions.hex_25.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrrParIffCuspidalProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspFactor
open Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.IndefiniteRowSideFullHecke Representation
variable {F : Type} [Field F] {r : ℕ}

theorem GlobalTheory.CuspFactor.diagBlock_emb_self (b : Fin r → ℕ) (c : ℕ) {d : ℕ} (h : Fintype.card (BlockEmbeddingFactors.Block b c) = d)
    (g : GL (Fin d) F) : diagBlock b c (BlockEmbeddingFactors.blockEmb b c h g) = BlockEmbeddingFactors.toBlock b c h g := by sorry
