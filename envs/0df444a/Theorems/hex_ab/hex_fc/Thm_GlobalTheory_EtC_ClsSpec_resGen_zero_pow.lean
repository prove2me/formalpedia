-- Prove2me | Theorems.hex_ab.hex_fc.Thm_GlobalTheory_EtC_ClsSpec_resGen_zero_pow
-- name    : GlobalTheory.EtC.ClsSpec.resGen_zero_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:42:31.920463+00:00
-- url     : https://prove2.me/theorems/abfca903-ca6f-5802-8ce1-462eb9fbff27
-- title:
--   Cls Spec: res Gen zero pow
-- statement:
--   The Cls Spec construction uses the res Gen zero pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtaleCocycleFirstChernClassTateTwist.lean#L170-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtaleCocycleFirstChernClassTateTwist.lean#L170-L176

import Mathlib
import Definitions.hex_36.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullHlComp
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRulesStatement
import Definitions.hex_e0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlueStatement
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_ef.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCochainEvEqOfNaturalStatement
import Definitions.hex_9d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexDifferentialValuesStatement
import Definitions.hex_ed.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPrimitiveRootAndRootsOfUnityStatement
import Definitions.hex_25.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleCocycleFirstChernClassTateTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC
open GlobalTheory.EtC.ClsSpec
variable {R : Type} [CommRing R]

theorem GlobalTheory.EtC.ClsSpec.resGen_zero_pow {q : ℕ} {U : Scheme.{0}} (ζ ξ : Prim q Γ(U, ⊤)) (a : (ZMod q)ˣ) (h : ξ.1 = ζ.1 ^ (a : ZMod q).val) :
    resGen 0 ξ = resGen 0 ζ := by sorry
