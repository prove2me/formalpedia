-- Prove2me | Theorems.hex_b0.hex_bf.Thm_GlobalTheory_DefFree_isProj_eig_average
-- name    : GlobalTheory.DefFree.isProj_eig_average
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:43:21.672379+00:00
-- url     : https://prove2.me/theorems/b0bfd26f-ff6b-5aea-927e-e302adbcc04e
-- title:
--   Def Free: is Proj eig average
-- statement:
--   The Def Free construction uses the is Proj eig average property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CardMulFinrankSubgroupEigenspaceOfTraceVanishes.lean#L8-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CardMulFinrankSubgroupEigenspaceOfTraceVanishes.lean#L8-L39

import Mathlib
import Definitions.hex_99.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FactTypePrime
import Definitions.hex_0e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CardMulFinrankSubgroupEigenspaceOfTraceVanishes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DefFree

theorem GlobalTheory.DefFree.isProj_eig_average {G M : Type} [Group G] [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ G M)
    (P : Subgroup G) [Fintype P] (χ : P →* ℂˣ) :
    LinearMap.IsProj (GlobalTheory.DefFree.eig ρ P fun g => ((χ g : ℂˣ) : ℂ))
      ((Fintype.card P : ℂ)⁻¹ • ∑ g : P, (((χ g)⁻¹ : ℂˣ) : ℂ) • (ρ g : M →ₗ[ℂ] M)) := by sorry
