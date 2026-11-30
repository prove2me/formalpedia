-- Prove2me | Theorems.hex_63.hex_d1.Thm_GlobalTheory_EisM_HeckeRel_eig_at
-- name    : GlobalTheory.EisM.HeckeRel.eig_at
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:55:20.443919+00:00
-- url     : https://prove2.me/theorems/63d1f8d8-1b85-5cc7-a5a7-a26daf1be774
-- title:
--   Hecke Rel: eig at
-- statement:
--   The Hecke Rel construction uses the eig at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DepletedCuspEigenformHeckeRelations.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DepletedCuspEigenformHeckeRelations.lean#L13-L17

import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_a9.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DepletedCuspEigenformHeckeRelations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
noncomputable section
open GlobalTheory GlobalTheory.EisM GlobalTheory.EisM.HeckeRel
variable {k N : ℕ} {χ : DirichletCharacter ℂ N} {g : ℕ → ℂ}

theorem GlobalTheory.EisM.HeckeRel.eig_at (h : Prim k N χ g) {q : ℕ} (hq : q.Prime) (hqN : ¬ q ∣ N) (n : ℕ) :
    g (q * n) = g q * g n - χ q * (q : ℂ) ^ (k - 1) * (if q ∣ n then g (n / q) else 0) := by sorry
