-- Prove2me | Theorems.hex_ce.hex_a0.Thm_CrystallineSemistableComparison_SheafSectionLemmas_epi_of_loc
-- name    : CrystallineSemistableComparison.SheafSectionLemmas.epi_of_loc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:08:30.470543+00:00
-- url     : https://prove2.me/theorems/cea05280-fd2f-53ff-84d5-6d520044488c
-- title:
--   Sheaf Section Lemmas: epi of loc
-- statement:
--   The Sheaf Section Lemmas construction uses the epi of loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/BocksteinSheafHomotopy/SheafSectionLemmas.lean#L45-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/BocksteinSheafHomotopy/SheafSectionLemmas.lean#L45-L54

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_ef.hex_50.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_SheafSectionLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open CrystallineSemistableComparison CrystallineSemistableComparison.SheafSectionLemmas
open GlobalTheory.EtC
variable {R : Type} [CommRing R]

theorem CrystallineSemistableComparison.SheafSectionLemmas.epi_of_loc {F G : Shv R} (φ : F ⟶ G)
    (h : ∀ (U : Scheme.{0}) (y : Sec G U), Loc U fun V g => ∃ x : Sec F V, Sec.map φ x = Sec.res g y) : Epi φ := by sorry
