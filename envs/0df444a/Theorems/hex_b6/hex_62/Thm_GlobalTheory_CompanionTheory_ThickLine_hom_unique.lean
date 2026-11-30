-- Prove2me | Theorems.hex_b6.hex_62.Thm_GlobalTheory_CompanionTheory_ThickLine_hom_unique
-- name    : GlobalTheory.CompanionTheory.ThickLine.hom_unique
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:01:27.084241+00:00
-- url     : https://prove2.me/theorems/b6621469-9e05-5880-aeab-d170d7b8d81f
-- title:
--   Thick Line: hom unique
-- statement:
--   The Thick Line construction uses the hom unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PowDvdFactorialMul.lean#L128-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PowDvdFactorialMul.lean#L128-L136

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_6e.hex_12.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_RingTrunc
import Definitions.hex_31.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapMemExt
import Definitions.hex_b4.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowDvdFactorialMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Polynomial DividedPowers GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThickLine
variable {O : Type} [CommRing O] {F : Fn O} {b : Base} {ht : b.t = 1} {κ : O →+* b.R ⧸ b.I}
variable (T : Thick (F.cr b ht κ)) (Q : PDPoly T.B) (η₀ : DividedPowers (Q.ext T.J)) (hη : Q.IsStd T.δ η₀)
  (hp : b.p ≠ 0)
variable {T Q η₀ hη hp}

theorem GlobalTheory.CompanionTheory.ThickLine.hom_unique {T' : Thick (F.cr b ht κ)} {ψ ψ' : line T Q η₀ hη hp ⟶ T'}
    (h : toLine T Q η₀ hη hp ≫ ψ = toLine T Q η₀ hη hp ≫ ψ') (he : ψ.φ (Q.e 1) = ψ'.φ (Q.e 1)) : ψ = ψ' := by sorry
