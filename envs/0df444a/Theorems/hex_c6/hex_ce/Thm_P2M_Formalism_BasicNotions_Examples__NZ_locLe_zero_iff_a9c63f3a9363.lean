-- Prove2me | Theorems.hex_c6.hex_ce.Thm_P2M_Formalism_BasicNotions_Examples__NZ_locLe_zero_iff_a9c63f3a9363
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_locLe_zero_iff_a9c63f3a9363
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:18:34.070683+00:00
-- url     : https://prove2.me/theorems/c6cede44-e3e6-598e-b47f-5c970f64167a
-- title:
--   P2 M Formalism Basic Notions Examples  NZ loc Le zero iff a9c63f3a9363: P2 M Formalism Basic Notions Examples  NZ loc Le zero iff a9c63f3a9363
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ loc Le zero iff a9c63f3a9363 construction uses the P2 M Formalism Basic Notions Examples  NZ loc Le zero iff a9c63f3a9363 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColD.lean#L151-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColD.lean#L151-L154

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
variable {D : D7} (c : LatCmp D)
variable {c} (N : NuData c)
variable (hspan : ∀ u, Submodule.span D.what₂.LL (DV.MramL D u : Set (D.div.Nu u).V) = ⊤)

theorem P2M_Formalism_BasicNotions_Examples__NZ_locLe_zero_iff_a9c63f3a9363 {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module (𝓞 K) V]
    (w : HeightOneSpectrum (𝓞 K)) (A B : Submodule (𝓞 K) V) : DV.LocLe w 0 A B ↔ ∀ x ∈ A, InLoc w B x := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«locLe_zero_iff» := P2M_Formalism_BasicNotions_Examples__NZ_locLe_zero_iff_a9c63f3a9363
