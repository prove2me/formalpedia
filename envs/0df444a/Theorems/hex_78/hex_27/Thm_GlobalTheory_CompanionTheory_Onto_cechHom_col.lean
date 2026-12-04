-- Prove2me | Theorems.hex_78.hex_27.Thm_GlobalTheory_CompanionTheory_Onto_cechHom_col
-- name    : GlobalTheory.CompanionTheory.Onto.cechHom_col
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T14:35:09.574787+00:00
-- url     : https://prove2.me/theorems/782736fd-5e75-53e1-8eb6-5bbf3cffb889
-- title:
--   Onto: cech Hom col
-- statement:
--   The Onto construction uses the cech Hom col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapHEmptyBij.lean#L110-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapHEmptyBij.lean#L110-L114

import Mathlib
import Definitions.hex_5c.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveRes
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_c7.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHEmptyBij
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
universe w w'
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Onto
variable {R : Type} [CommRing R]
variable {ι : Type} [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.Onto.cechHom_col {A B : Sy.{w} R ι} (m : A.Hom B)
    (h : ∀ S : Finset ι, S.Nonempty → ∀ n, Function.Bijective ((m.φ S).mapH n)) (p q : ℕ) :
    Function.Bijective (((cechHom m).col p).mapH q) := by sorry
