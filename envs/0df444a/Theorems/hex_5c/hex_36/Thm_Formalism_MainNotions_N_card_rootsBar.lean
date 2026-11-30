-- Prove2me | Theorems.hex_5c.hex_36.Thm_Formalism_MainNotions_N_card_rootsBar
-- name    : Formalism.MainNotions.N.card_rootsBar
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T19:43:31.282982+00:00
-- url     : https://prove2.me/theorems/5c36351a-7c93-5226-9db2-73fe6e0392a8
-- title:
--   N: card roots Bar
-- statement:
--   The N construction uses the card roots Bar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/ArchimedeanSignatureMatchingOfJointCond.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/ArchimedeanSignatureMatchingOfJointCond.lean#L32-L35

import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_ad.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ArchimedeanSignatureMatchingOfJointCond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open NumberField IsDedekindDomain
variable {g : ℕ} [Fact g.Prime]

theorem Formalism.MainNotions.N.card_rootsBar (a : (ZMod g)[X]) : Multiset.card (Formalism.CyclotomicNorms.rootsBar a) = a.natDegree := by sorry
