-- Prove2me | Theorems.hex_90.hex_af.Thm_P2M_Formalism_BasicNotions_Examples__NZ_lenLoc_self_502529d966fb
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_lenLoc_self_502529d966fb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:54:32.86524+00:00
-- url     : https://prove2.me/theorems/90af9047-d1e7-5c7d-8795-b3e3eda28662
-- title:
--   P2 M Formalism Basic Notions Examples  NZ len Loc self 502529d966fb: P2 M Formalism Basic Notions Examples  NZ len Loc self 502529d966fb
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ len Loc self 502529d966fb construction uses the P2 M Formalism Basic Notions Examples  NZ len Loc self 502529d966fb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowX.lean#L29-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowX.lean#L29-L35

import Definitions.hex_8d.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowW
import Definitions.hex_bd.hex_3d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColG
import Definitions.hex_48.hex_a6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowX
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
variable (D : D7)

theorem P2M_Formalism_BasicNotions_Examples__NZ_lenLoc_self_502529d966fb {V : Type} [AddCommGroup V] [Module (𝓞 D.what₂.LL) V] (w : HeightOneSpectrum (𝓞 D.what₂.LL))
    (A : Submodule (𝓞 D.what₂.LL) V) : DV.lenLoc w A A = 0 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«lenLoc_self» := P2M_Formalism_BasicNotions_Examples__NZ_lenLoc_self_502529d966fb
