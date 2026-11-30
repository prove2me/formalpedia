-- Prove2me | Theorems.hex_c8.hex_9a.Thm_GlobalTheory_Shin_DescentAll_isCl_cusp
-- name    : GlobalTheory.Shin.DescentAll.isCl_cusp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:56:04.949918+00:00
-- url     : https://prove2.me/theorems/c89a8958-fab0-55d5-bea3-6ff160c39d37
-- title:
--   Descent All: is Cl cusp
-- statement:
--   The Descent All construction uses the is Cl cusp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGermBaseChange.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGermBaseChange.lean#L34-L39

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_59.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHarishChandraInductionGLIsTwistedClassFunStatement
import Definitions.hex_d7.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCharacterHarishChandraProductCuspidalGLOfRegulStatement
import Definitions.hex_3c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraProductCuspidalGLListPropertiesStatement
import Definitions.hex_4f.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLOneLeftRightUnitStatement
import Definitions.hex_70.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHarishChandraIsotypicPartStatement
import Definitions.hex_02.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInCharacterIsotypicPartSelfStatement
import Definitions.hex_28.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShintaniLiftHarishChandraInductionEqTwistedStatement
import Definitions.hex_a1.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShintaniLiftKillsCuspDivisibleDegree
import Definitions.hex_0f.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShintaniLiftKillsCuspOfDegreeNotDvd
import Definitions.hex_77.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftAllPreservesDegreeAndRegularity
import Definitions.hex_ec.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGermBaseChange
import Theorems.hex_f0.hex_27.Thm_GlobalTheory_Shin_ListProd_isCl_cusp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.DescentAll

theorem GlobalTheory.Shin.DescentAll.isCl_cusp (F : Type) [Field F] [Finite F] (θ : AlgebraicClosure F →* ℂ) (m k : ℕ) :
    IsCl (cusp θ m k) := by sorry
