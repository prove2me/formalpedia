-- Prove2me | Theorems.hex_ad.hex_d1.Thm_GlobalTheory_BKIntegralToRational_trep_apply
-- name    : GlobalTheory.BKIntegralToRational.trep_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T18:03:34.756713+00:00
-- url     : https://prove2.me/theorems/add13c7d-a03a-5579-96c9-6ba65b85d3eb
-- title:
--   BKIntegral To Rational: trep apply
-- statement:
--   The BKIntegral To Rational construction uses the trep apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RestrictionH1MemBlochKato.lean#L104-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RestrictionH1MemBlochKato.lean#L104-L109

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

theorem GlobalTheory.BKIntegralToRational.trep_apply (ψ : GE D →* (D.ntw.Ok i k)ˣ) (g : GE D) (hg : ψ g = 1)
    (x : Fin D.R.r → KmodO (D.ntw.Ok i k)) (a : Fin D.R.r) :
    Gen.Trep i s k ψ g x a = ∑ b, toOk D i k
      (((latT D i s g : GL (Fin D.R.r) (D.ntw.O0 i)) : Matrix (Fin D.R.r) (Fin D.R.r) _) a b) • x b := by sorry
