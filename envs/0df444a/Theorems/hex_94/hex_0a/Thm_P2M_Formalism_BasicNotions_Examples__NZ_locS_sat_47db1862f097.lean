-- Prove2me | Theorems.hex_94.hex_0a.Thm_P2M_Formalism_BasicNotions_Examples__NZ_locS_sat_47db1862f097
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_locS_sat_47db1862f097
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:55:25.209294+00:00
-- url     : https://prove2.me/theorems/940a8f47-b1a9-5f8a-83fe-052b29254a3f
-- title:
--   P2 M Formalism Basic Notions Examples  NZ loc S sat 47db1862f097: P2 M Formalism Basic Notions Examples  NZ loc S sat 47db1862f097
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ loc S sat 47db1862f097 construction uses the P2 M Formalism Basic Notions Examples  NZ loc S sat 47db1862f097 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColD.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColD.lean#L30-L33

import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_5b.hex_50.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColB
import Definitions.hex_85.hex_cb.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColD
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
variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module (𝓞 K) V]

theorem P2M_Formalism_BasicNotions_Examples__NZ_locS_sat_47db1862f097 (w : HeightOneSpectrum (𝓞 K)) (B : Submodule (𝓞 K) V) (s : 𝓞 K) (hs : s ∉ w.asIdeal) (x : V)
    (h : s • x ∈ locS w B) : x ∈ locS w B := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«locS_sat» := P2M_Formalism_BasicNotions_Examples__NZ_locS_sat_47db1862f097
