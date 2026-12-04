-- Prove2me | Theorems.hex_d5.hex_e2.Thm_GlobalTheory_PstLine_roots_le_of_line
-- name    : GlobalTheory.PstLine.roots_le_of_line
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T05:33:09.037621+00:00
-- url     : https://prove2.me/theorems/d5e28e6d-884b-591e-aa88-a4e3dd1b34c9
-- title:
--   Pst Line: roots le of line
-- statement:
--   The Pst Line construction uses the roots le of line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalGaloisRepDecompositionInduced.lean#L262-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalGaloisRepDecompositionInduced.lean#L262-L295

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_49.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfWdMkPhiDPow
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WdParameterMonodromyZeroIffPotentiallyCrystallin
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CharpolyEqOfIsNilpotentSub
import Definitions.hex_35.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalGaloisRepDecompositionInduced
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.Pst
open GlobalTheory.WeilDeligne Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open GlobalTheory GlobalTheory.PstLine

theorem GlobalTheory.PstLine.roots_le_of_line {W₁ W₂ W : Type} [AddCommGroup W₁] [Module ℂ W₁] [FiniteDimensional ℂ W₁]
    [AddCommGroup W₂] [Module ℂ W₂] [FiniteDimensional ℂ W₂] [AddCommGroup W] [Module ℂ W]
    (h1 : finrank ℂ W₁ = 1) (T₁ : End ℂ W₁) (T₂ : End ℂ W₂) (T : End ℂ W) (F₁ : W₁ →ₗ[ℂ] W) (F₂ : W₂ →ₗ[ℂ] W)
    (hF₁ : ∃ u, F₁ u ≠ 0) (hF₂ : Function.Surjective F₂) (h₁ : ∀ y, F₁ (T₁ y) = T (F₁ y))
    (h₂ : ∀ y, F₂ (T₂ y) = T (F₂ y)) : T₁.charpoly.roots ≤ T₂.charpoly.roots := by sorry
