-- Prove2me | Theorems.hex_ac.hex_de.Thm_GlobalTheory_CompanionTheory_PfCompl_isCompl_existsUnique
-- name    : GlobalTheory.CompanionTheory.PfCompl.isCompl_existsUnique
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:31:07.634312+00:00
-- url     : https://prove2.me/theorems/acde76c1-0be6-5bc9-bc84-2b1f3f5398f0
-- title:
--   Pf Compl: is Compl exists Unique
-- statement:
--   The Pf Compl construction uses the is Compl exists Unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsComplExistsUnique.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsComplExistsUnique.lean#L10-L15

import Mathlib
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_e9.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueCompEq
import Definitions.hex_00.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsComplExistsUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.D
open scoped LaurentPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PfCompl

theorem GlobalTheory.CompanionTheory.PfCompl.isCompl_existsUnique :
    ∀ (B : Type) [CommRing B] (T : Type) [CommRing T] (π : B) (g : B →+* T), IsCompl π g →
      ∀ (T₁ : Type) [CommRing T₁] (x : B →+* T₁), IsAdicComplete (Ideal.span {x π}) T₁ →
        ∃! ψ : T →+* T₁, ψ.comp g = x := by sorry
