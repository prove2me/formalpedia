-- Prove2me | Theorems.hex_63.hex_33.Thm_GlobalTheory_EisM_PetAdj_K_right
-- name    : GlobalTheory.EisM.PetAdj.K_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:21:59.589719+00:00
-- url     : https://prove2.me/theorems/6333ec78-ce96-5f00-ad9e-5fafa2fc3a58
-- title:
--   Pet Adj: K right
-- statement:
--   The Pet Adj construction uses the K right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PeterssonDoubleCosetAdjoint.lean#L63-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PeterssonDoubleCosetAdjoint.lean#L63-L95

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_97.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DoubleCosetAdjointOfInvariantWeightStatement
import Definitions.hex_bc.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashIntMatrixPosDetPropertiesStatement
import Definitions.hex_4d.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PeterssonDoubleCosetAdjoint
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
open GlobalTheory GlobalTheory.EisM GlobalTheory.EisM.PetAdj

theorem GlobalTheory.EisM.PetAdj.K_right (k L N : ℕ) (ε : DirichletCharacter ℂ N) (h f : ℍ → ℂ) (hk : 1 ≤ k) (hNL : N ∣ L)
    (hh : Inv k L (ch ε) h) (γ : SL(2, ℤ)) (hγ : (L : ℤ) ∣ γ 1 0) (δ : M2) (hδ : 0 < δ.det) (τ : ℍ) :
    K k N ε h f (δ * (γ : M2)) τ = K k N ε h f δ (γ • τ) := by sorry
