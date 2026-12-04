-- Prove2me | Theorems.hex_54.hex_a1.Thm_GlobalTheory_HeckeFinTrivial_eq_one_of_trivial_on_finite
-- name    : GlobalTheory.HeckeFinTrivial.eq_one_of_trivial_on_finite
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:19:18.5076+00:00
-- url     : https://prove2.me/theorems/54a13bf8-86f9-588d-804d-36b8c5d74703
-- title:
--   Hecke Fin Trivial: eq one of trivial on finite
-- statement:
--   The Hecke Fin Trivial construction uses the eq one of trivial on finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeCharEqOneOfTrivialFinitePartOne.lean#L65-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeCharEqOneOfTrivialFinitePartOne.lean#L65-L113

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_a2.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RealAdelesCmFieldEquivComplexCmType
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmTypeRestrictRealSubfieldInfinitePlaceBijective
import Definitions.hex_28.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRealChartInfiniteAdelesCmType
import Definitions.hex_98.hex_75.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsArchimedeanAdeleChartOfRealChart
import Definitions.hex_a3.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenCongruenceIdelesAndRealFiniteParts
import Definitions.hex_6a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharEqOneOfTrivialFinitePartOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Links Formalism.L2.JoinChr Formalism.L2.Host
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeckeFinTrivial
set_option maxHeartbeats 1000000
open GlobalTheory.FockCompare

theorem GlobalTheory.HeckeFinTrivial.eq_one_of_trivial_on_finite : ∀ (D : D7) (c : (AE D)ˣ →* Circle), IsHeckeChar D c → (∀ x : (AE D)ˣ, infPart D (x : AE D) = 1 → c x = 1) → ∀ x, c x = 1 := by sorry
