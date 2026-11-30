-- Prove2me | Theorems.hex_7c.hex_f2.Thm_CompanionTheory_Groth_GrothendieckRing_bil_single
-- name    : CompanionTheory.Groth.GrothendieckRing.bil_single
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:36:16.715263+00:00
-- url     : https://prove2.me/theorems/7cf21ff4-cd1a-5cb2-8406-26fc4436d791
-- title:
--   Grothendieck Ring: bil single
-- statement:
--   The Grothendieck Ring construction uses the bil single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/GrothendieckRingPolynomial/SingleEqSmulSingle.lean#L64-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/GrothendieckRingPolynomial/SingleEqSmulSingle.lean#L64-L65

import Mathlib
import Definitions.hex_f2.hex_fc.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_ProdList
import Definitions.hex_44.hex_86.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_SingleEqSmulSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M Zc.Cos
set_option synthInstance.maxHeartbeats 400000
open CompanionTheory CompanionTheory.Groth
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open CompanionTheory.Groth.GrothendieckRing
variable {ι M : Type*} [AddCommGroup M]
variable (C : ι → ι → M)

theorem CompanionTheory.Groth.GrothendieckRing.bil_single (x y : ι) : bil C (Finsupp.single x 1) (Finsupp.single y 1) = C x y := by sorry
