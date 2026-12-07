-- Prove2me | Theorems.hex_85.hex_36.Thm_GlobalTheory_FunExt_ConjLift_coe_conjW
-- name    : GlobalTheory.FunExt.ConjLift.coe_conjW
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:04:34.026863+00:00
-- url     : https://prove2.me/theorems/853608fa-bee8-5f39-b4ef-551b137671ea
-- title:
--   Conj Lift: coe conj W
-- statement:
--   The Conj Lift construction uses the coe conj W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConjLMemWeil.lean#L58-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConjLMemWeil.lean#L58-L59

import Mathlib
import Definitions.hex_f1.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsOrbitProd
import Definitions.hex_bd.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjLMemWeil
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.FunExt
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.FunExt GlobalTheory.FunExt.ConjLift
variable {K L Ω : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [Field Ω] [Algebra K Ω] [Algebra L Ω]
variable (s : L ≃ₐ[K] L) (g : G K Ω) (hgs : ∀ x : L, g (algebraMap L Ω x) = algebraMap L Ω (s x))
include hgs
variable {A : ValuationSubring Ω}

theorem GlobalTheory.FunExt.ConjLift.coe_conjW (hgA : g ∈ Dec (F := K) A) {u : HeightOneSpectrum (𝓞 L)} (h' : IsPlaceOver A u) (τ : Weil h')
    (z : Ω) : (conjW s g hgs hgA h' τ : G L Ω) z = g⁻¹ ((τ : G L Ω) (g z)) := by sorry

attribute [defeq] GlobalTheory.FunExt.ConjLift.coe_conjW
