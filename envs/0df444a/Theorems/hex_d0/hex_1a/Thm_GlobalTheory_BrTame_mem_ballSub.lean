-- Prove2me | Theorems.hex_d0.hex_1a.Thm_GlobalTheory_BrTame_mem_ballSub
-- name    : GlobalTheory.BrTame.mem_ballSub
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T12:02:23.557697+00:00
-- url     : https://prove2.me/theorems/d01a9161-af1e-53fd-b2a7-cbb108bed017
-- title:
--   Br Tame: mem ball Sub
-- statement:
--   The Br Tame construction uses the mem ball Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TameCochainCocycleExtension.lean#L18-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TameCochainCocycleExtension.lean#L18-L18

import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_03.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertiaTorsionQuotientConjInvariantDecompositionStatement
import Definitions.hex_02.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CyclotomicCharCongruentOneOnDecompositionGroupStatement
import Definitions.hex_29.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ImportsAlt
import Definitions.hex_f1.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TameCochainCocycleExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory GlobalTheory.BrTame
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.BrTame.mem_ballSub {r : ℝ} {hr : 0 ≤ r} {x : PadicAlgCl l} : x ∈ ballSub r hr ↔ ‖x‖ ≤ r := by sorry
