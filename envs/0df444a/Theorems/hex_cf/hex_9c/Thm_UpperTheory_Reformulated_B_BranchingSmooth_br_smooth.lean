-- Prove2me | Theorems.hex_cf.hex_9c.Thm_UpperTheory_Reformulated_B_BranchingSmooth_br_smooth
-- name    : UpperTheory.Reformulated.B.BranchingSmooth.br_smooth
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T09:58:19.137638+00:00
-- url     : https://prove2.me/theorems/cf9ce21a-1fed-51d9-8260-a969a0ce779f
-- title:
--   Branching Smooth: br smooth
-- statement:
--   The Branching Smooth construction uses the br smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/BranchingSmooth.lean#L54-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/BranchingSmooth.lean#L54-L70

import Mathlib
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_1d.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_ContinuousTorusCharacter
import Definitions.hex_d1.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_Distinct
import Definitions.hex_d7.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_IwMemMul
import Definitions.hex_91.hex_84.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_Brauer
import Definitions.hex_ab.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriTraceOfBorelCasselman
import Definitions.hex_e7.hex_6f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FixedSubgroup
import Definitions.hex_d4.hex_d4.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CongruenceSubgroupEventually
import Definitions.hex_5a.hex_a2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DiagonalConjugateMem
import Definitions.hex_12.hex_d1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_BranchingSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.BranchingSmooth.br_smooth :
    ∀ {k : Type} [inst : Field k] [inst_1 : ValuativeRel k] [inst_2 : TopologicalSpace k]
      [inst_3 : IsNonarchimedeanLocalField k] {n : ℕ} {V : Type} [inst_4 : AddCommGroup V] [inst_5 : _root_.Module ℂ V]
      (π : Representation ℂ (GL (Fin n) k) V), GlobalTheory.PRep.IsSmooth π → (UpperTheory.V.Hi.glIwa k n).Smooth π := by sorry
