-- Prove2me | Theorems.hex_9c.hex_46.Thm_P2M_Formalism_BasicNotions_Examples__NZ_l_etaJ_tie_622d3203fe60
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_l_etaJ_tie_622d3203fe60
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:01:24.478434+00:00
-- url     : https://prove2.me/theorems/9c460e4c-da79-57d6-9620-e68824603a1c
-- title:
--   P2 M Formalism Basic Notions Examples  NZ l eta J tie 622d3203fe60: P2 M Formalism Basic Notions Examples  NZ l eta J tie 622d3203fe60
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ l eta J tie 622d3203fe60 construction uses the P2 M Formalism Basic Notions Examples  NZ l eta J tie 622d3203fe60 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZTypeG.lean#L449-L455
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZTypeG.lean#L449-L455

import Definitions.hex_2c.hex_2c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleNewtypesIdempotentZero
import Definitions.hex_f8.hex_c8.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeG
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
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
variable {R : Ranks} (H : Host R)

theorem P2M_Formalism_BasicNotions_Examples__NZ_l_etaJ_tie_622d3203fe60 (what₂ : Rows.Data R) (h : NHyp H what₂)
    (lab : ∀ k, what₂.FT → Fin R.f → Polynomial (ZMod (H.g k)))
    (hlab : ∀ k σ v, (lab k σ v).Monic ∧ (lab k σ v).natDegree = R.r) (hη : ∀ j w, what₂.etaJ j w = 0) :
    ∀ j w, 1 ≤ j → j ≤ R.m → what₂.etaJ j w = ∑ i ∈ (ndL H what₂ h lab hlab).locs j w, (ndL H what₂ h lab hlab).etaLoc i := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«l_etaJ_tie» := P2M_Formalism_BasicNotions_Examples__NZ_l_etaJ_tie_622d3203fe60
