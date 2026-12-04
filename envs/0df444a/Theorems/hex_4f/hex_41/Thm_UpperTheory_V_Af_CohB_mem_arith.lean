-- Prove2me | Theorems.hex_4f.hex_41.Thm_UpperTheory_V_Af_CohB_mem_arith
-- name    : UpperTheory.V.Af.CohB.mem_arith
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:33:55.670947+00:00
-- url     : https://prove2.me/theorems/4f417a1e-4242-50a2-9112-0d866e3b7558
-- title:
--   Coh B: mem arith
-- statement:
--   The Coh B construction uses the mem arith property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/HomologyRank/RankHomology.lean#L142-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/HomologyRank/RankHomology.lean#L142-L144

import Mathlib
import Definitions.hex_30.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_KLevTop
import Definitions.hex_65.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_GelfandKazhdanReal
import Definitions.hex_ca.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HomologyRank_RankHomology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep CategoryTheory
open scoped Matrix
open UpperTheory UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.CohB
variable (F : Type) [Field F] [NumberField F] (n : ℕ)
variable {F n}

theorem UpperTheory.V.Af.CohB.mem_arith {g : GL (Fin n) (Af F)} {U : Subgroup (GL (Fin n) (Af F))} {γ : GL (Fin n) F} :
    γ ∈ arith g U ↔ g⁻¹ * ratAf F n γ * g ∈ U := by sorry
