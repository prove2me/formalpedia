-- Prove2me | Theorems.hex_7b.hex_78.Thm_Formalism_MainNotions_Inhab_one_mod_facts
-- name    : Formalism.MainNotions.Inhab.one_mod_facts
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:51:39.991546+00:00
-- url     : https://prove2.me/theorems/7b781c18-5a50-5c4c-bd3d-b4ba24119fae
-- title:
--   Inhab: one mod facts
-- statement:
--   The Inhab construction uses the one mod facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TwoPrimeFieldMemLevelOfCoprime.lean#L91-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TwoPrimeFieldMemLevelOfCoprime.lean#L91-L103

import Definitions.hex_49.hex_26.Def_Formalism_SharpRestriction_InertJacobiLevels_PrimeSupply
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_47.hex_0c.Def_Formalism_CyclotomicNorms_IrreducibilityOfGoodTuple
import Definitions.hex_8a.hex_95.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldMemLevelOfCoprime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition NumberField IsDedekindDomain
open scoped Pointwise

theorem Formalism.MainNotions.Inhab.one_mod_facts {φ : Formalism.HC.Frame} (H : Formalism.HC.HostRaw φ) {g : ℕ} (h1 : 1 < g) (hg : g ≡ 1 [MOD H.condN]) :
    ¬ g ∣ H.condN ∧ g ∉ H.small ∧ g ≠ 2 ∧ g ≠ H.q ∧ g ≠ H.d ∧ jacobiSym (-(H.q : ℤ)) g = 1 ∧
      jacobiSym (-(H.d : ℤ)) g = 1 := by sorry
