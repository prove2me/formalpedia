-- Prove2me | Theorems.hex_79.hex_12.Thm_P2M_Formalism_BasicNotions_Examples__NZ_inj_of_iso_599a76180782
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_inj_of_iso_599a76180782
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:16:59.179912+00:00
-- url     : https://prove2.me/theorems/79129446-5fb0-5f18-8889-392cfa12cfb7
-- title:
--   P2 M Formalism Basic Notions Examples  NZ inj of iso 599a76180782: P2 M Formalism Basic Notions Examples  NZ inj of iso 599a76180782
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ inj of iso 599a76180782 construction uses the P2 M Formalism Basic Notions Examples  NZ inj of iso 599a76180782 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowG.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowG.lean#L14-L20

import Definitions.hex_cc.hex_29.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowF
import Definitions.hex_f2.hex_aa.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowG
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

theorem P2M_Formalism_BasicNotions_Examples__NZ_inj_of_iso_599a76180782 {μ} (hiso : ∀ x y, inner ℂ (S.iota μ x) (S.iota μ y) = inner ℂ x y) :
    Function.Injective (S.iota μ) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«inj_of_iso» := P2M_Formalism_BasicNotions_Examples__NZ_inj_of_iso_599a76180782
