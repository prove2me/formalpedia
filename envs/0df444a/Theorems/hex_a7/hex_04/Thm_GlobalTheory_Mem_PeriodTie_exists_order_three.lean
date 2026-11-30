-- Prove2me | Theorems.hex_a7.hex_04.Thm_GlobalTheory_Mem_PeriodTie_exists_order_three
-- name    : GlobalTheory.Mem.PeriodTie.exists_order_three
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T22:37:47.085154+00:00
-- url     : https://prove2.me/theorems/a7041a37-73f5-59d8-bc1a-9c4afeb07333
-- title:
--   Period Tie: exists order three
-- statement:
--   The Period Tie construction uses the exists order three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsOrderThree.lean#L98-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsOrderThree.lean#L98-L130

import Mathlib
import Definitions.hex_7a.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeanSquareEvenThetaTwelfthRootInvariant
import Definitions.hex_29.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPoints
import Definitions.hex_ad.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LatticeDeterminedByInvariants
import Definitions.hex_90.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HasRationalTorsionIffMemRange
import Definitions.hex_bc.hex_d4.Def_Formalism_LocalToGlobal_GlobalTheory_LinkTiesTh
import Definitions.hex_4b.hex_2b.Def_Formalism_LocalToGlobal_GlobalTheory_NormSqLatticeFunctionEq
import Definitions.hex_20.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HalfPeriodThetaDifferentiableAndSignedTranslateI
import Definitions.hex_fb.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOrderThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.PeriodTie
open PeriodPair GlobalTheory.ConjPoint

theorem GlobalTheory.Mem.PeriodTie.exists_order_three (L : PeriodPair) {β : ℂ} {d : ℕ} (hd : 0 < d) (hβ : β ^ 2 = -d)
    (hL : ∀ l ∈ L.lattice, β * l ∈ L.lattice) :
    ∃ t, 3 * t ∈ L.lattice ∧ (β - 1) * t ∉ L.lattice ∧ (β + 1) * t ∉ L.lattice := by sorry
