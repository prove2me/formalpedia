-- Prove2me | Theorems.hex_56.hex_72.Thm_GlobalTheory_LowerMembersRule_nodup_of_isParam
-- name    : GlobalTheory.LowerMembersRule.nodup_of_isParam
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:23:44.792179+00:00
-- url     : https://prove2.me/theorems/5672e84e-c165-55a1-ac7b-7d1aaa0520e7
-- title:
--   Lower Members Rule: nodup of is Param
-- statement:
--   The Lower Members Rule construction uses the nodup of is Param property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LowerTowerLiftsVanishOnFock.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LowerTowerLiftsVanishOnFock.lean#L19-L26

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_0f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NoInvariantPairingSmallerFockDiscreteSeriesStatement
import Definitions.hex_70.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SignBlockDeterminantOne
import Definitions.hex_ab.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowerTowerLiftsVanishOnFock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LowerMembersRule
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Matrix GlobalTheory.Chain GlobalTheory.Chain.RealIt
open GlobalTheory.IndefiniteRowSideFullHecke.KTypeExtension (kFin)
open scoped TensorProduct InnerProductSpace
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix GlobalTheory.Chain.RealIt.LocalFromCover

theorem GlobalTheory.LowerMembersRule.nodup_of_isParam {p q : ℕ} {l₁ l₂ : List ℚ} (h1 : l₁.length = p) (h2 : l₂.length = q)
    (h : IsParam (ofBlocks l₁ l₂ : Ix p q → ℚ)) : l₁.Nodup ∧ l₂.Nodup := by sorry
