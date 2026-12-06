-- Prove2me | Theorems.hex_9b.hex_3b.Thm_GlobalTheory_CMRealAlg_isAlgPos_of_compNorm
-- name    : GlobalTheory.CMRealAlg.isAlgPos_of_compNorm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T17:48:02.587987+00:00
-- url     : https://prove2.me/theorems/9b3b3e15-bf3a-59b0-9626-be6215d6806e
-- title:
--   CMReal Alg: is Alg Pos of comp Norm
-- statement:
--   The CMReal Alg construction uses the is Alg Pos of comp Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeCharRealSubfieldAlgebraicOfCompNormIntegral.lean#L26-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeCharRealSubfieldAlgebraicOfCompNormIntegral.lean#L26-L78

import Mathlib
import Definitions.hex_5f.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__PolarizedGaloisRepPublished_da19d98d5139afde
import Definitions.hex_dd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__GaloisRepOfPolarizedPair_becd909cd37054e1
import Definitions.hex_15.hex_a7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LocalLanglandsExists_8b8d22b5931339c7
import Definitions.hex_dc.hex_94.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LocalConverseGL_414189254d607d2a
import Definitions.hex_8b.hex_b1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsExhaustionGL_80d5d41743c10de7
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_df.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__StandardFunctorsFiniteLength_93eb2991d501e04b
import Definitions.hex_d8.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsAlgebraicHeckeCharOfWeightOfIntegerExpo
import Definitions.hex_b0.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApplyIdeleMapInfIdeleNegOne
import Definitions.hex_90.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IdeleMapOfAlgebraMaximalRealSubfieldInjectiveStatement
import Definitions.hex_65.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IdeleMapNormToMaxRealInfiniteIdeleStatement
import Definitions.hex_9a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IdeleMapInfDiagMaxRealSubfieldCmStatement
import Definitions.hex_de.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CmFieldProdEmbeddingsRegroupMaximalRealStatement
import Definitions.hex_02.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExponentHeckeCharCompNormConjEmbeddingStatement
import Definitions.hex_cd.hex_40.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharRealSubfieldAlgebraicOfCompNormIntegral
import Theorems.hex_5c.hex_9b.Thm_Formalism_DivisionValues_compNorm
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.Published GlobalTheory.TheRec GlobalTheory.ContraPair
open GlobalTheory.CuspRep.InfType GlobalTheory.CuspRep.AlgExpo
open GlobalTheory GlobalTheory.CMRealAlg

theorem GlobalTheory.CMRealAlg.isAlgPos_of_compNorm : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (χ : HChar (maximalRealSubfield E)),
    (∀ τ : E →+* ℂ, ∃ k : ℤ, expo (compNorm E χ) τ = k) → ∃ n : (maximalRealSubfield E →+* ℂ) → ℤ, IsAlgPos χ n := by sorry
