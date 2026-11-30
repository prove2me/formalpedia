-- Prove2me | Theorems.hex_62.hex_64.Thm_GlobalTheory_CompanionTheory_WordProd_RowCell_leviEmb_dropPlacing
-- name    : GlobalTheory.CompanionTheory.WordProd.RowCell.leviEmb_dropPlacing
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:08:02.467023+00:00
-- url     : https://prove2.me/theorems/6264bc54-5654-5002-b067-af9d8ea02b6b
-- title:
--   Row Cell: levi Emb drop Placing
-- statement:
--   The Row Cell construction uses the levi Emb drop Placing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetMultiplicityOrderEmbedding.lean#L54-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetMultiplicityOrderEmbedding.lean#L54-L64

import Mathlib
import Definitions.hex_ee.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClOfSelf
import Definitions.hex_32.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedProductDropZeroFactors
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_3a.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityOrderEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M GlobalTheory.CompanionTheory.WordProd
open GlobalTheory.CompanionTheory.FineProd (dropHom)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WordProd GlobalTheory.CompanionTheory.WordProd.RowCell
variable {r r' N : ℕ} (d : Fin r → ℕ) (o : Fin r' → Fin r) (ho : StrictMono o)
  (hz : ∀ j, d j ≠ 0 → j ∈ Set.range o)
variable (k : Type) [Field k] (f : (Σ j, Fin (d j)) ≃ Fin N)

theorem GlobalTheory.CompanionTheory.WordProd.RowCell.leviEmb_dropPlacing (g : Levi k fun j => Fin (d j)) :
    leviEmb k f g = leviEmb k (dropPlacing d o ho hz f) (dropHom d o g) := by sorry
