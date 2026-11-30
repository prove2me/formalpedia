-- Prove2me | Theorems.hex_9b.hex_a6.Thm_P2M_Formalism_BasicNotions_Examples__NZ_resChar_mem_548cad937c64
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_resChar_mem_548cad937c64
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:18:35.496249+00:00
-- url     : https://prove2.me/theorems/9ba6636a-f183-5ba8-9b96-ef2de30a89c7
-- title:
--   P2 M Formalism Basic Notions Examples  NZ res Char mem 548cad937c64: P2 M Formalism Basic Notions Examples  NZ res Char mem 548cad937c64
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ res Char mem 548cad937c64 construction uses the P2 M Formalism Basic Notions Examples  NZ res Char mem 548cad937c64 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColD.lean#L144-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColD.lean#L144-L147

import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_5b.hex_50.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColB
import Definitions.hex_85.hex_cb.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColD
import Theorems.hex_9d.hex_d9.Thm_Formalism_BasicNotions_resChar_mem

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
open NumberField IsDedekindDomain Formalism.MainNotions.G Classical
variable {D : D7} (c : LatCmp D)
variable {c} (N : NuData c)

theorem P2M_Formalism_BasicNotions_Examples__NZ_resChar_mem_548cad937c64 (w : D.what₂.places.Pl) : ((D.what₂.places.resChar w : ℕ) : 𝓞 D.what₂.LL) ∈ (D.plEq w).asIdeal := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«resChar_mem» := P2M_Formalism_BasicNotions_Examples__NZ_resChar_mem_548cad937c64
