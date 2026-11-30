-- Prove2me | Theorems.hex_6c.hex_18.Thm_P2M_Formalism_BasicNotions_Examples__NZ_emb_isWH_7193d2137243
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_emb_isWH_7193d2137243
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:55:50.146586+00:00
-- url     : https://prove2.me/theorems/6c18fe66-a533-53b7-8a13-23992c11d92b
-- title:
--   P2 M Formalism Basic Notions Examples  NZ emb is WH 7193d2137243: P2 M Formalism Basic Notions Examples  NZ emb is WH 7193d2137243
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ emb is WH 7193d2137243 construction uses the P2 M Formalism Basic Notions Examples  NZ emb is WH 7193d2137243 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevD.lean#L45-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevD.lean#L45-L59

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_emb_isWH_7193d2137243 (v : Fin P.nV) (s : Fin (P.n' v)) (f : MvPolynomial (Fin (P.m + 1) × Fin (P.m + 1)) Kf)
    (μ : Fin (P.m + 1) → ℕ) (hf : IsWeightedHomogeneous (rowW (P.m + 1) (P.m + 1)) f μ) :
    IsWeightedHomogeneous (om P) (P.vEmb v (blockEmb Kf s f)) (atV P v μ) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«emb_isWH» := P2M_Formalism_BasicNotions_Examples__NZ_emb_isWH_7193d2137243
