-- Prove2me | Theorems.hex_cc.hex_a5.Thm_GlobalTheory_Shin_LiftHc_count
-- name    : GlobalTheory.Shin.LiftHc.count
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:57:23.43393+00:00
-- url     : https://prove2.me/theorems/cca5358b-babc-5511-9da4-d7e5ae95ce8e
-- title:
--   Lift Hc: count
-- statement:
--   The Lift Hc construction uses the count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShintaniLiftHarishChandraInductionEqTwisted.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShintaniLiftHarishChandraInductionEqTwisted.lean#L49-L52

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_59.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHarishChandraInductionGLIsTwistedClassFunStatement
import Definitions.hex_6c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockParabolicSubgroupLeviProjectionStatement
import Definitions.hex_cc.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisTwistedNormGLDiagonalBlocksStatement
import Definitions.hex_7a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EveryElementIsNorm
import Definitions.hex_76.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUpperTwistedConjIffDefinedOverBaseStatement
import Definitions.hex_16.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeLiftClassFunction
import Definitions.hex_48.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateIntoAdjoinedAlgebra
import Definitions.hex_da.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardComapMulFinsumEqFinsumFibresStatement
import Definitions.hex_3d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlocksTwistedConjBlockUpperTriangularStatement
import Definitions.hex_da.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinConjInParStatement
import Definitions.hex_84.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShintaniLiftHarishChandraInductionEqTwisted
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
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.LiftHc

theorem GlobalTheory.Shin.LiftHc.count {G₀ G : Type} [Group G₀] [Group G] [Finite G₀] [Finite G] (ι : G₀ →* G)
    (H : Subgroup G) (T : G → ℂ) (hT : ∀ y, T y ≠ 0 → ∃ k p, p ∈ H ∧ y = ι k * p) :
    (Nat.card (H.comap ι) : ℂ) * ∑ᶠ y, T y = ∑ᶠ k : G₀, ∑ᶠ p : H, T (ι k * p) := by sorry
