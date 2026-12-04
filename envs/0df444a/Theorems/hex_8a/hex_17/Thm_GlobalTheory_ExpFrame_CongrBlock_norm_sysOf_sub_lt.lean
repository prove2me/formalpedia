-- Prove2me | Theorems.hex_8a.hex_17.Thm_GlobalTheory_ExpFrame_CongrBlock_norm_sysOf_sub_lt
-- name    : GlobalTheory.ExpFrame.CongrBlock.norm_sysOf_sub_lt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:28:33.339351+00:00
-- url     : https://prove2.me/theorems/8a17e0d7-b827-5e38-8d58-8966d3684355
-- title:
--   Congr Block: norm sys Of sub lt
-- statement:
--   The Congr Block construction uses the norm sys Of sub lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockDataOfCongruentHeckeSystem.lean#L48-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockDataOfCongruentHeckeSystem.lean#L48-L53

import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_43.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevDegreeOneIffCheb_897d6ff5a2cb8115
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_81.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyEqRankPartMul
import Definitions.hex_d1.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockDataOfCongruentHeckeSystem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.DIV GlobalTheory.ExpFrame Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds Formalism.CohomologicalDescent.LD Formalism.RankGapBounds.FormsTensorLocalization
open Polynomial ReciprocityTheory.Gal Formalism.ConjugateSelfDual GlobalTheory.CharpolyFrobDense
open GlobalTheory GlobalTheory.ExpFrame GlobalTheory.ExpFrame.CongrBlock

theorem GlobalTheory.ExpFrame.CongrBlock.norm_sysOf_sub_lt {l : ℕ} [Fact l.Prime] {Pl I : Type} (n : ℕ) (pt : Pl → Fin n → I) {θ θ0 : I → Qbar l}
    (h : ∀ i, ‖θ i - θ0 i‖ < 1) (P : Pl) (k : ℕ) : ‖sysOf n pt θ P k - sysOf n pt θ0 P k‖ < 1 := by sorry
