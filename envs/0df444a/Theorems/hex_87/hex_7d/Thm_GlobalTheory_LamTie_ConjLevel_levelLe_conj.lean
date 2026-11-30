-- Prove2me | Theorems.hex_87.hex_7d.Thm_GlobalTheory_LamTie_ConjLevel_levelLe_conj
-- name    : GlobalTheory.LamTie.ConjLevel.levelLe_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:44:03.8898+00:00
-- url     : https://prove2.me/theorems/877d44a2-afae-52e8-b5ba-700f71961e1e
-- title:
--   Conj Level: level Le conj
-- statement:
--   The Conj Level construction uses the level Le conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LevelLeConjugateSplit.lean#L101-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LevelLeConjugateSplit.lean#L101-L105

import Mathlib
import Definitions.hex_57.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAuxiliaryHeckeCharacter
import Definitions.hex_3c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharUnramifiedInverseSplitPair
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_fd.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelLeConjugateSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.CMVal.Euler GlobalTheory.CMVal.Euler.SplitPair
open GlobalTheory GlobalTheory.LamTie GlobalTheory.LamTie.ConjLevel
variable {E : Type} [Field E] [NumberField E]
open Formalism.BasicNotions GlobalTheory.ToricDenom

theorem GlobalTheory.LamTie.ConjLevel.levelLe_conj : ∀ (R : Ranks) (H : Formalism.BasicNotions.Host R) (χ : Formalism.L2.Host.HChar H.E), χ.TrivOn H.F →
    ∀ w w' : HeightOneSpectrum (𝓞 H.E), below w = below w' → Splits (below w) → ∀ n : ℕ, χ.LevelLe w n → χ.LevelLe w' n := by sorry
