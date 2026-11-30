-- Prove2me | Theorems.hex_bb.hex_87.Thm_GlobalTheory_UnipMean_core_conj
-- name    : GlobalTheory.UnipMean.core_conj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:14:28.23165+00:00
-- url     : https://prove2.me/theorems/bb87500c-12dd-5762-aeab-d31160a62b40
-- title:
--   Unip Mean: core conj
-- statement:
--   The Unip Mean construction uses the core conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdjEqZeroOfSymplO.lean#L95-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdjEqZeroOfSymplO.lean#L95-L127

import Mathlib
import Definitions.hex_5e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisOApplyZero
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_36.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjEqZeroOfSymplO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.UnipMean
variable {K S : Type} [CommRing K] [Ring S] [Algebra K S] {p q x : S}

theorem GlobalTheory.UnipMean.core_conj {G : Type} [Group G] (φ : G →* S) (hφ : Function.Injective φ) (hpp : p * p = p) (hqq : q * q = q)
    (hpq : p * q = 0) (hqp : q * p = 0) (h1 : x * p = 0) (h2 : q * x = 0) (h3 : x = p * x + x * q - p * x * q)
    {g a b : G} (hg : φ g = 1 + x) {t t' u u' : K} (ht : t = 2) (htt : 2 * t' = 1) (hu : u = 3) (huu : 3 * u' = 1)
    (ha : φ a = levi t t' p q) (hb : φ b = levi u u' p q) :
    a * ((g * g)⁻¹ * (a * g * a⁻¹)) * a⁻¹ = ((g * g)⁻¹ * (a * g * a⁻¹)) ^ 4 ∧
    b * ((g * g)⁻¹ * (a * g * a⁻¹)) * b⁻¹ = ((g * g)⁻¹ * (a * g * a⁻¹)) ^ 9 := by sorry
