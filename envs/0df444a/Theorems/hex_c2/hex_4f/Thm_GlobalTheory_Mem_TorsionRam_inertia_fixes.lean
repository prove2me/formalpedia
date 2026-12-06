-- Prove2me | Theorems.hex_c2.hex_4f.Thm_GlobalTheory_Mem_TorsionRam_inertia_fixes
-- name    : GlobalTheory.Mem.TorsionRam.inertia_fixes
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:43:40.045098+00:00
-- url     : https://prove2.me/theorems/c24fd973-d6dd-5605-8d5b-98302d37b95d
-- title:
--   Torsion Ram: inertia fixes
-- statement:
--   The Torsion Ram construction uses the inertia fixes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DvdDiscrTorsionField.lean#L227-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DvdDiscrTorsionField.lean#L227-L286

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_09.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsLineOfAddAddEqZero
import Definitions.hex_ba.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NatCastMulFinrankMemDifferentIdeal
import Definitions.hex_7e.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvdDiscrTorsionField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Fld
open scoped nonZeroDivisors IntermediateField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.TorsionRam
open WeierstrassCurve WeierstrassCurve.Affine
variable {F H M : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Field M] [NumberField M]
open Classical

theorem GlobalTheory.Mem.TorsionRam.inertia_fixes [Algebra F H] [Algebra H M] [Algebra F M] [IsScalarTower F H M] (A : WeierstrassCurve F)
    (w : HeightOneSpectrum (𝓞 M)) (v : HeightOneSpectrum (𝓞 F)) (hv : v.asIdeal = w.asIdeal.under (𝓞 F))
    (h2 : ((2 : ℕ) : 𝓞 M) ∉ w.asIdeal) (h3 : ((3 : ℕ) : 𝓞 M) ∉ w.asIdeal) (C : VariableChange F)
    (hC : (C • A).HasGoodReduction (v.valuationSubringAtPrime F)) (σ : M ≃ₐ[H] M)
    (hσ : ∀ x : 𝓞 M, σ • x - x ∈ w.asIdeal) {x y : M} (h : (A.baseChange M).toAffine.Nonsingular x y)
    (h12 : 12 • Point.some x y h = 0) : σ x = x ∧ σ y = y := by sorry
