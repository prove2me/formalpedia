-- Prove2me | Theorems.hex_80.hex_a2.Thm_P2M_Formalism_BasicNotions_Examples__NZ_prodF_isWH_b9e98695915b
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_prodF_isWH_b9e98695915b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:58:28.353486+00:00
-- url     : https://prove2.me/theorems/80a2a542-1b19-5361-98ad-5bd03ca684ac
-- title:
--   P2 M Formalism Basic Notions Examples  NZ prod F is WH b9e98695915b: P2 M Formalism Basic Notions Examples  NZ prod F is WH b9e98695915b
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ prod F is WH b9e98695915b construction uses the P2 M Formalism Basic Notions Examples  NZ prod F is WH b9e98695915b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevD.lean#L64-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevD.lean#L64-L74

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
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf)

theorem P2M_Formalism_BasicNotions_Examples__NZ_prodF_isWH_b9e98695915b (F : ∀ v, Fin (P.n' v) → MvPolynomial (Fin (P.m + 1) × Fin (P.m + 1)) Kf)
    (μ : ∀ v, Fin (P.n' v) → Fin (P.m + 1) → ℕ)
    (h : ∀ v s, IsWeightedHomogeneous (rowW (P.m + 1) (P.m + 1)) (F v s) (μ v s)) :
    IsWeightedHomogeneous (om P) (prodF P F) (wtOf P μ) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«prodF_isWH» := P2M_Formalism_BasicNotions_Examples__NZ_prodF_isWH_b9e98695915b
