-- Prove2me | Theorems.hex_49.hex_27.Thm_GlobalTheory_T_primeBelowComplexEmbeddingLabel_isMaximal_card
-- name    : GlobalTheory.T.primeBelowComplexEmbeddingLabel_isMaximal_card
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:00:04.170909+00:00
-- url     : https://prove2.me/theorems/4927ef25-3d29-5839-8855-80eb055b7b85
-- title:
--   T: prime Below Complex Embedding Label is Maximal card
-- statement:
--   The T construction uses the prime Below Complex Embedding Label is Maximal card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimeBelowComplexEmbeddingLabelIsMaximalCardStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimeBelowComplexEmbeddingLabelIsMaximalCardStatement.lean#L6-L7

import Mathlib
import Definitions.hex_86.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeBelowComplexEmbeddingLabelIsMaximalCard
import Definitions.hex_1c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueEqZeroIffV
import Definitions.hex_14.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeBelowComplexEmbeddingLabelIsMaximalCardStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPowerSeries IsLocalRing ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FGDepth GlobalTheory.CharDepth GlobalTheory.FactorDepth GlobalTheory.IndefiniteRowSideFullHecke.TypedPartSplitPrimes GlobalTheory.PrimePart
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.primeBelowComplexEmbeddingLabel_isMaximal_card : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (l : Level H) (c : Coeff l) (p : ℕ) [Fact p.Prime] (T : CDVR) (io : c.F →+* T.Fr) (X : ValExt T p), ∀ τ : E →+* ℂ, (primeBelow io X τ).IsMaximal ∧ ∃ h : ℕ, 0 < h ∧ Nat.card (𝓞 E ⧸ primeBelow io X τ) = p ^ h := by sorry
