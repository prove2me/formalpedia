-- Prove2me | Theorems.hex_bf.hex_ee.Thm_P2M_Formalism_BasicNotions_Examples__NZ_isWH_prod_6ec25105b24f
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_isWH_prod_6ec25105b24f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:55:28.207305+00:00
-- url     : https://prove2.me/theorems/bfeef4ae-83ee-502f-973d-e60298dc9b77
-- title:
--   P2 M Formalism Basic Notions Examples  NZ is WH prod 6ec25105b24f: P2 M Formalism Basic Notions Examples  NZ is WH prod 6ec25105b24f
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ is WH prod 6ec25105b24f construction uses the P2 M Formalism Basic Notions Examples  NZ is WH prod 6ec25105b24f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevD.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevD.lean#L28-L30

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_isWH_prod_6ec25105b24f {ι : Type*} (s : Finset ι) (w : σ → M) (φ : ι → MvPolynomial σ R) (n : ι → M)
    (h : ∀ i ∈ s, IsWeightedHomogeneous w (φ i) (n i)) :
    IsWeightedHomogeneous w (∏ i ∈ s, φ i) (∑ i ∈ s, n i) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«isWH_prod» := P2M_Formalism_BasicNotions_Examples__NZ_isWH_prod_6ec25105b24f
