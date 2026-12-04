-- Prove2me | Theorems.hex_a3.hex_72.Thm_P2M_GlobalTheory_ProdSubquot_nontrivial_of_prod__a68ac37b7d22
-- name    : P2M_GlobalTheory_ProdSubquot_nontrivial_of_prod__a68ac37b7d22
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:17:21.226829+00:00
-- url     : https://prove2.me/theorems/a3726743-1ee4-5030-b53b-22b774f3f827
-- title:
--   P2 M Global Theory Prod Subquot nontrivial of prod  a68ac37b7d22: P2 M Global Theory Prod Subquot nontrivial of prod  a68ac37b7d22
-- statement:
--   The P2 M Global Theory Prod Subquot nontrivial of prod  a68ac37b7d22 construction uses the P2 M Global Theory Prod Subquot nontrivial of prod  a68ac37b7d22 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IrreducibleSubquotientParabolicProductTwoFiniteL.lean#L80-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IrreducibleSubquotientParabolicProductTwoFiniteL.lean#L80-L97

import Mathlib
import Definitions.hex_b7.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSubquotientOfExactMiddleIrreducibleStatement
import Definitions.hex_30.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PropertyDescendsFiniteLengthToIrreducibleSubquotStatement
import Definitions.hex_8f.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicInductionPreservesInjectiveAndExactnessStatement
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_92.hex_89.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__UnlinkedProductIrreducible_fff344d9bb1525d2
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_53.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInSupportOfMultiProd
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
import Definitions.hex_c8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEquivDetCharacterOfIrreducibleRankLeOne
import Definitions.hex_b7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IrreducibleSubquotientParabolicProductTwoFiniteL
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.ProdSubquot

theorem P2M_GlobalTheory_ProdSubquot_nontrivial_of_prod__a68ac37b7d22 {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {r t : ℕ} (π : Irr k (r + t)) {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (σ₁ : Representation ℂ (GL (Fin r) k) X) (σ₂ : Representation ℂ (GL (Fin t) k) Y)
    (h : IsSubquotient π.π (prod₂ σ₁ σ₂)) : Nontrivial X ∧ Nontrivial Y := by sorry

alias «GlobalTheory».«ProdSubquot».«nontrivial_of_prod₂» := P2M_GlobalTheory_ProdSubquot_nontrivial_of_prod__a68ac37b7d22
