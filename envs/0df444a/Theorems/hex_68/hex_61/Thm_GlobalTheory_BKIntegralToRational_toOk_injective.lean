-- Prove2me | Theorems.hex_68.hex_61.Thm_GlobalTheory_BKIntegralToRational_toOk_injective
-- name    : GlobalTheory.BKIntegralToRational.toOk_injective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T18:27:21.974123+00:00
-- url     : https://prove2.me/theorems/6861ffc7-82d0-51a2-a964-71dc51ae578d
-- title:
--   BKIntegral To Rational: to Ok injective
-- statement:
--   The BKIntegral To Rational construction uses the to Ok injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RestrictionH1MemBlochKato.lean#L91-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RestrictionH1MemBlochKato.lean#L91-L92

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_80.hex_f7.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerCrystallineCocycles
import Definitions.hex_af.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RestrictionH1MemBlochKato
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction GlobalTheory.IndefiniteRowSideFullHecke.SelmerCrystallineCocycles
open GlobalTheory GlobalTheory.BKIntegralToRational
variable (D : D7) (i : D.ntw.Tw) (s : D.ntw.Sig i) (k : ℕ)

theorem GlobalTheory.BKIntegralToRational.toOk_injective : Function.Injective (toOk D i k) := by sorry
