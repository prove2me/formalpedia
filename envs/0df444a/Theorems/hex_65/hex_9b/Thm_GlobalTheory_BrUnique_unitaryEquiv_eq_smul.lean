-- Prove2me | Theorems.hex_65.hex_9b.Thm_GlobalTheory_BrUnique_unitaryEquiv_eq_smul
-- name    : GlobalTheory.BrUnique.unitaryEquiv_eq_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T17:24:01.809979+00:00
-- url     : https://prove2.me/theorems/659b112f-a2c9-5238-8db7-51cd097d1d8f
-- title:
--   Br Unique: unitary Equiv eq smul
-- statement:
--   The Br Unique construction uses the unitary Equiv eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryEquivEqSmul.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryEquivEqSmul.lean#L36-L40

import Mathlib
import Definitions.hex_5f.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InvVolConjLevelOne
import Definitions.hex_81.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BranchingPairingMemCoefficientField
import Definitions.hex_c9.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsFunForm
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StatementWithTransposeOfBranching
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_42.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EquivariantGLOfEquivariantUnitaryCoefficientSpacStatement
import Definitions.hex_0b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqSmulBrStdOfEquivariantStatement
import Definitions.hex_52.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryEquivEqSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col
open GlobalTheory GlobalTheory.BrUnique
variable {ι : Type} [Fintype ι] {N n : ℕ}

theorem GlobalTheory.BrUnique.unitaryEquiv_eq_smul (hN : N = n + 1) (hn : 1 ≤ n) {Λ : ι → DomWeight N} {σ : ι → DomWeight n}
    (hI : ∀ τ, Br.Interlace hN (Λ τ) (σ τ)) (hS : ∀ τ, Br.SameShift (Λ τ) (σ τ)) (φ : VV ℂ Λ →ₗ[ℂ] VV ℂ σ)
    (hφ : ∀ (u : ι → Matrix.unitaryGroup (Fin n) ℂ) (v : VV ℂ Λ), φ (rhoK Λ (diagU hN u) v) = rhoK σ (uGL u) (φ v)) :
    ∃ c : ℂ, φ = c • Br.brStd hN Λ σ := by sorry
