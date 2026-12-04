-- Prove2me | Theorems.hex_a0.hex_29.Thm_P2M_Formalism_BasicNotions_Examples__NZ_nprime_of_5f5d6d647597
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_nprime_of_5f5d6d647597
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:53:55.705106+00:00
-- url     : https://prove2.me/theorems/a02911e5-05e4-53bc-b693-b14c45166cd1
-- title:
--   P2 M Formalism Basic Notions Examples  NZ nprime of 5f5d6d647597: P2 M Formalism Basic Notions Examples  NZ nprime of 5f5d6d647597
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ nprime of 5f5d6d647597 construction uses the P2 M Formalism Basic Notions Examples  NZ nprime of 5f5d6d647597 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowX.lean#L14-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowX.lean#L14-L27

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_nprime_of_5f5d6d647597 (L : SizeData₂ D) (hs : L.supp = ∅) (hN : ∀ u, L.NuLat u = (D.div.Nu u).L) : DV.NprimeDef D L := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«nprime_of» := P2M_Formalism_BasicNotions_Examples__NZ_nprime_of_5f5d6d647597
