-- Prove2me | Theorems.hex_73.hex_a8.Thm_P2M_Formalism_BasicNotions_Examples__NZ_isWH_rename_39ceaf2d5f68
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_isWH_rename_39ceaf2d5f68
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:55:36.045056+00:00
-- url     : https://prove2.me/theorems/73a8bd43-c83d-5f85-9e5b-7ed888a93095
-- title:
--   P2 M Formalism Basic Notions Examples  NZ is WH rename 39ceaf2d5f68: P2 M Formalism Basic Notions Examples  NZ is WH rename 39ceaf2d5f68
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ is WH rename 39ceaf2d5f68 construction uses the P2 M Formalism Basic Notions Examples  NZ is WH rename 39ceaf2d5f68 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevD.lean#L15-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevD.lean#L15-L26

import Definitions.hex_75.hex_e0.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevC
import Definitions.hex_d6.hex_c3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.G.Model
variable {R σ τ M N : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]

theorem P2M_Formalism_BasicNotions_Examples__NZ_isWH_rename_39ceaf2d5f68 (g : σ → τ) (w1 : σ → M) (w2 : τ → N) (L : M →+ N) (hL : ∀ x, w2 (g x) = L (w1 x))
    (f : MvPolynomial σ R) (μ : M) (hf : IsWeightedHomogeneous w1 f μ) :
    IsWeightedHomogeneous w2 (rename g f) (L μ) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«isWH_rename» := P2M_Formalism_BasicNotions_Examples__NZ_isWH_rename_39ceaf2d5f68
