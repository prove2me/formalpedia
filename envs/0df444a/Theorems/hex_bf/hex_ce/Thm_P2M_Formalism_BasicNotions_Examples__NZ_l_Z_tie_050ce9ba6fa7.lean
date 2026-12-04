-- Prove2me | Theorems.hex_bf.hex_ce.Thm_P2M_Formalism_BasicNotions_Examples__NZ_l_Z_tie_050ce9ba6fa7
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_l_Z_tie_050ce9ba6fa7
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:01:21.493697+00:00
-- url     : https://prove2.me/theorems/bfced43c-95f3-542d-9c1d-2f868ab54483
-- title:
--   P2 M Formalism Basic Notions Examples  NZ l Z tie 050ce9ba6fa7: P2 M Formalism Basic Notions Examples  NZ l Z tie 050ce9ba6fa7
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ l Z tie 050ce9ba6fa7 construction uses the P2 M Formalism Basic Notions Examples  NZ l Z tie 050ce9ba6fa7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZTypeG.lean#L436-L440
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZTypeG.lean#L436-L440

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_l_Z_tie_050ce9ba6fa7 (what₂ : Rows.Data R) (h : NHyp H what₂)
    (lab : ∀ k, what₂.FT → Fin R.f → Polynomial (ZMod (H.g k)))
    (hlab : ∀ k σ v, (lab k σ v).Monic ∧ (lab k σ v).natDegree = R.r) :
    ∀ i x, x ∈ (ndL H what₂ h lab hlab).Z i ↔ x ∈ Formalism.MainNotions.N.ZN (ndL H what₂ h lab hlab) (nautL H what₂ h lab hlab) i := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«l_Z_tie» := P2M_Formalism_BasicNotions_Examples__NZ_l_Z_tie_050ce9ba6fa7
