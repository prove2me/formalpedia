-- Prove2me | Theorems.hex_67.hex_d2.Thm_UpperTheory_N_Num_split_arith
-- name    : UpperTheory.N.Num.split_arith
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:20:38.838186+00:00
-- url     : https://prove2.me/theorems/67d2786a-95d7-5efc-8d08-0ad7b42835f7
-- title:
--   Num: split arith
-- statement:
--   The Num construction uses the split arith property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/NumSplit.lean#L120-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/NumSplit.lean#L120-L168

import Mathlib
import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_2e.hex_ba.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumParameters
import Definitions.hex_66.hex_03.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
open UpperTheory UpperTheory.N UpperTheory.N.Num
variable {D : D7}

theorem UpperTheory.N.Num.split_arith {f m r t V Λ c y A A' k k' v e b h S : ℝ} (hm1 : 1 ≤ m) (hmf : m ≤ f) (hr0 : 0 ≤ r) (hrt : r ≤ t)
    (ht : 1 ≤ t) (hV : 1 ≤ V) (hΛ : 1 ≤ Λ) (hc : 1 ≤ c) (hA0 : 0 ≤ A) (hA : A ≤ 2 * f) (hA' : A' ≤ 2 * f)
    (hk0 : 0 ≤ k) (hk : k ≤ 2 * f) (hk' : k' ≤ 2 * f) (hv0 : 0 ≤ v) (hv : v ≤ t * Λ) (he0 : 0 ≤ e) (he : e ≤ c * y)
    (hb0 : 0 ≤ b) (hb : b ≤ c * t * f * V * Λ) (hh : h ≤ c * Λ)
    (hS : S ≤ A * (m * (2 * e + v)) + k * (e + 2 * v + 2 * (c * r * f * V * Λ))) :
    S + t * ((A' + 2 * k') * b) + 4 * V * (k + 1) * v + t * k * h ≤
      6 * c * f * m * y + 30 * c * f ^ 2 * t ^ 2 * V * Λ := by sorry
