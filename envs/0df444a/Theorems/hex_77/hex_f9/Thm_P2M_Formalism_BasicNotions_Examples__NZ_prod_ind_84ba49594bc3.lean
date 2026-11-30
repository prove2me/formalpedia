-- Prove2me | Theorems.hex_77.hex_f9.Thm_P2M_Formalism_BasicNotions_Examples__NZ_prod_ind_84ba49594bc3
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_prod_ind_84ba49594bc3
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:55:41.414423+00:00
-- url     : https://prove2.me/theorems/77f9d180-b9cf-5a52-af55-70fb48115567
-- title:
--   P2 M Formalism Basic Notions Examples  NZ prod ind 84ba49594bc3: P2 M Formalism Basic Notions Examples  NZ prod ind 84ba49594bc3
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ prod ind 84ba49594bc3 construction uses the P2 M Formalism Basic Notions Examples  NZ prod ind 84ba49594bc3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowV.lean#L76-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowV.lean#L76-L83

import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_56.hex_61.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowV
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.BasicNotions MvPolynomial
variable {Lt : Type} (N0 N1 : ℕ) (l : ℕ) [Fact l.Prime]
open Classical

theorem P2M_Formalism_BasicNotions_Examples__NZ_prod_ind_84ba49594bc3 {σ : Type} (t : σ → ℂ_[l]) (ht : ∀ k, t k = 0 ∨ t k = 1) (μ : σ →₀ ℕ) :
    (μ.prod fun k e => t k ^ e) = if ∀ k ∈ μ.support, t k = 1 then 1 else 0 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«prod_ind» := P2M_Formalism_BasicNotions_Examples__NZ_prod_ind_84ba49594bc3
