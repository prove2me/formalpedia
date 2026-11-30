-- Prove2me | Theorems.hex_b1.hex_79.Thm_GlobalTheory_ExportCompare_good_part_bot_of_translate
-- name    : GlobalTheory.ExportCompare.good_part_bot_of_translate
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:27:54.894148+00:00
-- url     : https://prove2.me/theorems/b1793d8c-ab7b-504c-bb1f-18a6a446a111
-- title:
--   Export Compare: good part bot of translate
-- statement:
--   The Export Compare construction uses the good part bot of translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GoodPartMemBasisSeries.lean#L584-L602
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GoodPartMemBasisSeries.lean#L584-L602

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_c9.hex_89.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_ToricLatticeDenominators
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_0d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodPartMemBasisSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen
open scoped TensorProduct
open GlobalTheory GlobalTheory.ExportCompare
open GlobalTheory.IndefiniteRowSideFullHecke
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
  (Y : NExp D.R D.host D.what₂ D.LL0 N X) (i : X.Tw) (j : ℕ) (b : Bool)
variable (E : Formalism.MainNotions.IntegralHeckeForms.ExpDat Y)

theorem GlobalTheory.ExportCompare.good_part_bot_of_translate {n : ℕ} (d : Fin n → Y.Dat i j b) (h : ToricLatticeDenominators.IsBasisSeries Y i j b d)
    (g : G0g N) (hg : ∀ a, ∃ a', Y.th i j b a' = Y.actG i j b g (Y.th i j b a))
    (u u' : Y.U) (hu : (u' : G0g N) * g = g * u) (hψ : Y.psiU i b u' ≠ Y.psiU i b u) :
    ToricLatticeDenominators.V0 Y i j b = ⊥ := by sorry
