-- Prove2me | Theorems.hex_c6.hex_1b.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_DT_flag_basis
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.Sh.DT.flag_basis
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:35:59.297259+00:00
-- url     : https://prove2.me/theorems/c61b0e1d-bc55-5f8b-a9cd-ef03cf6184d8
-- title:
--   DT: flag basis
-- statement:
--   The DT construction uses the flag basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/EvaluationAtUniformizerPower.lean#L627-L745
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/EvaluationAtUniformizerPower.lean#L627-L745

import Mathlib
import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_7c.hex_54.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillerLevCoreOf
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsXPowMul
import Definitions.hex_4c.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_QpEqUnit
import Definitions.hex_a4.hex_21.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_JumpsLetExists
import Definitions.hex_70.hex_82.Def_Formalism_SharpRestriction_LevelLetterCocycles_CardBasisEq
import Definitions.hex_10.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerMemDeltaInvariants
import Definitions.hex_51.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqZeroOfPowDvd
import Definitions.hex_3a.hex_72.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmaDN0OfAdmits
import Definitions.hex_66.hex_4c.Def_Formalism_SharpRestriction_LevelLetterCocycles_EvaluationAtUniformizerPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical PowerSeries
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.Sh Formalism.MainNotions.RamifiedCoefficientChains.Sh.DT
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.RamifiedCoefficientChains.Sh.DT.flag_basis [FiniteDimensional K V] (F : ℤ → Submodule K V) (hF : Antitone F) (lo : ℤ) (N : ℕ)
    (hlo : F lo = ⊤) (hhi : F (lo + N) = ⊥) :
    ∃ (b : Module.Basis (Fin (Module.finrank K V)) K V) (α : Fin (Module.finrank K V) → ℤ),
      (∀ k, lo ≤ α k ∧ α k < lo + N) ∧ (∀ k, b k ∈ F (α k)) ∧
      (∀ a, ∀ y ∈ F a, ∀ k, α k < a → b.coord k y = 0) ∧
      (∀ a, ((Finset.univ.filter fun k => a ≤ α k).card : ℕ) = Module.finrank K (F a)) := by sorry
