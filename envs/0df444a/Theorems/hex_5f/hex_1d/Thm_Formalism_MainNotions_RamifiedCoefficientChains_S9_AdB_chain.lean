-- Prove2me | Theorems.hex_5f.hex_1d.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_AdB_chain
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.S9.AdB.chain
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T13:44:11.972861+00:00
-- url     : https://prove2.me/theorems/5f1d54ed-9807-536d-a9de-d74a3d7c1268
-- title:
--   Ad B: chain
-- statement:
--   The Ad B construction uses the chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RingClausesAtUniformizer.lean#L118-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RingClausesAtUniformizer.lean#L118-L145

import Definitions.hex_77.hex_09.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfRestriction
import Definitions.hex_66.hex_4c.Def_Formalism_SharpRestriction_LevelLetterCocycles_EvaluationAtUniformizerPower
import Definitions.hex_cd.hex_fe.Def_Formalism_SharpRestriction_LevelLetterCocycles_DualLemmaOfDeterminant
import Definitions.hex_65.hex_b2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvOZeroHigh
import Definitions.hex_4c.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMultVNonneg
import Definitions.hex_de.hex_6d.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_FilDimOf
import Definitions.hex_7a.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingClausesAtUniformizer
import Theorems.hex_e5.hex_ba.Thm_Formalism_MainNotions_UnusedSlot80_PhiPowers_chain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical Module Submodule
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.AdB
variable {O : Type*} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O]
variable {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module O M]

theorem Formalism.MainNotions.RamifiedCoefficientChains.S9.AdB.chain (b : Basis ι O M) (F : ℕ → Submodule O M) (hF : ∀ k, F (k + 1) ≤ F k)
    (hsat : ∀ k, Formalism.MainNotions.UnusedSlot80.UnivF.Sat (F k)) (K : ℕ) :
    ∃ b' : Basis ι O M, ∀ k ≤ K, F k = span O (b' '' {i | b' i ∈ F k}) := by sorry
