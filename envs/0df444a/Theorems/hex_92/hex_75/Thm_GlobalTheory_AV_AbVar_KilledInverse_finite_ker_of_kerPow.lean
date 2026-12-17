-- Prove2me | Theorems.hex_92.hex_75.Thm_GlobalTheory_AV_AbVar_KilledInverse_finite_ker_of_kerPow
-- name    : GlobalTheory.AV.AbVar.KilledInverse.finite_ker_of_kerPow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:59:40.922521+00:00
-- url     : https://prove2.me/theorems/92756bfa-49c8-5741-a2fd-773273c83ada
-- title:
--   Killed Inverse: finite ker of ker Pow
-- statement:
--   The Killed Inverse construction uses the finite ker of ker Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeExistsCompEqNsmulOfKernelKilled.lean#L43-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeExistsCompEqNsmulOfKernelKilled.lean#L43-L55

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_31.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuasiInverseDeg
import Definitions.hex_8e.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveOfIsFiniteOfDimEqAbelianVarietyHom
import Definitions.hex_fd.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsogenyKernelFiniteAlgebraFinrankEqDegree
import Definitions.hex_87.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKernelPartOrderPrimeToP
import Definitions.hex_ab.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeExistsCompEqNsmulOfKernelKilled
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.AV.AbVar.KilledInverse
open GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.AV.KerPart GlobalTheory.AV.AbVar.InvDegInverse
variable {k : Type} [Field k]

theorem GlobalTheory.AV.AbVar.KilledInverse.finite_ker_of_kerPow {A B : AbVar k} (f : A ⟶ B) (e : ℕ) {H : Type} [CommRing H] [Algebra k H]
    {i : ptOver k H ⟶ A.X} (hi : KerPow f e H i) (hH : Module.finrank k H ≠ 0)
    (hkill : ∀ (T : Over (Sp k)) (x : T ⟶ A.X), x ≫ f.hom = 1 → x ^ e = 1) : Finite (ptMap f).ker := by sorry
