-- Prove2me | Theorems.hex_a5.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__NZ_iotaQ_bij__df7969f362db
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_iotaQ_bij__df7969f362db
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:24:39.674869+00:00
-- url     : https://prove2.me/theorems/a54b219b-b705-5ab2-bc00-6d6aade5a540
-- title:
--   P2 M Formalism Basic Notions Examples  NZ iota Q bij  df7969f362db: P2 M Formalism Basic Notions Examples  NZ iota Q bij  df7969f362db
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ iota Q bij  df7969f362db construction uses the P2 M Formalism Basic Notions Examples  NZ iota Q bij  df7969f362db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowP.lean#L56-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowP.lean#L56-L59

import Definitions.hex_f2.hex_aa.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowG
import Definitions.hex_fb.hex_54.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowP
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
variable {D : D7} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE]
  (S : RowSide D EE)
variable {μ : D.what₂.Tup} (s : EE →ₗ[ℂ] S.Amb μ) (hs : ∀ y, S.iota μ (s y) = y)
  (hV : ∀ y, s y ∈ S.V0 μ) (hU : ∀ y, ∀ u ∈ S.Usp μ, inner ℂ u (s y) = 0)
  (hiso : ∀ y z, inner ℂ (s y) (s z) = inner ℂ y z)
include hs hV hU

theorem P2M_Formalism_BasicNotions_Examples__NZ_iotaQ_bij__df7969f362db : Function.Bijective (S.iotaQ μ) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«iotaQ_bij'» := P2M_Formalism_BasicNotions_Examples__NZ_iotaQ_bij__df7969f362db
