-- Prove2me | Theorems.hex_80.hex_b5.Thm_GlobalTheory_CompanionTheory_CompDich_dich_comp
-- name    : GlobalTheory.CompanionTheory.CompDich.dich_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:27:18.199332+00:00
-- url     : https://prove2.me/theorems/80b53894-bd8a-5e52-ad53-84b6499c39e7
-- title:
--   Comp Dich: dich comp
-- statement:
--   The Comp Dich construction uses the dich comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdempotentLocalizationDichotomy.lean#L16-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdempotentLocalizationDichotomy.lean#L16-L65

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_d2.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIdempotentComplementIff
import Definitions.hex_01.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentLocalizationDichotomy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CompDich

theorem GlobalTheory.CompanionTheory.CompDich.dich_comp : ∀ {S : Type} [CommRing S] (ϖ : S) (P : Ideal S), P.IsPrime →
    (Val ϖ → Dich (Ideal.Quotient.mk (compI P) ϖ)) ∧
    (ϖ ∈ nonZeroDivisors S → Ideal.Quotient.mk (compI P) ϖ ∈ nonZeroDivisors (S ⧸ compI P)) := by sorry
