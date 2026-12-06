-- Prove2me | Theorems.hex_b8.hex_e3.Thm_GlobalTheory_KapOrb_CongNorm_val_le_one_of_mem_KGL
-- name    : GlobalTheory.KapOrb.CongNorm.val_le_one_of_mem_KGL
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T19:02:00.202489+00:00
-- url     : https://prove2.me/theorems/b8e39ef7-730b-5dee-afb8-cef2242207b2
-- title:
--   Cong Norm: val le one of mem KGL
-- statement:
--   The Cong Norm construction uses the val le one of mem KGL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjMemPrincipalCongruenceSubgroupIff.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjMemPrincipalCongruenceSubgroupIff.lean#L26-L31

import Mathlib
import Definitions.hex_40.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusOfSpec
import Definitions.hex_ec.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralSummandGoodPlaceIndicator
import Definitions.hex_98.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMemPrincipalCongruenceSubgroupIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT GlobalTheory.KapLat GlobalTheory.KapOrb
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.KapOrb GlobalTheory.KapOrb.CongNorm
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.KapOrb.CongNorm.val_le_one_of_mem_KGL (w : Pl E) {n : ℕ} {g : GLw n w} (hg : g ∈ GlobalTheory.LFun.KGL w n) (i j : Fin n) :
    Valued.v (g.val i j) ≤ 1 := by sorry
