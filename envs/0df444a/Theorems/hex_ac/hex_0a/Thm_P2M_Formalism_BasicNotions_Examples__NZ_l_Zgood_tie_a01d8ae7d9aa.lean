-- Prove2me | Theorems.hex_ac.hex_0a.Thm_P2M_Formalism_BasicNotions_Examples__NZ_l_Zgood_tie_a01d8ae7d9aa
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_l_Zgood_tie_a01d8ae7d9aa
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:01:22.56803+00:00
-- url     : https://prove2.me/theorems/ac0a7ead-ee8d-5395-a4c6-c6f4c20ad086
-- title:
--   P2 M Formalism Basic Notions Examples  NZ l Zgood tie a01d8ae7d9aa: P2 M Formalism Basic Notions Examples  NZ l Zgood tie a01d8ae7d9aa
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ l Zgood tie a01d8ae7d9aa construction uses the P2 M Formalism Basic Notions Examples  NZ l Zgood tie a01d8ae7d9aa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZTypeG.lean#L442-L447
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZTypeG.lean#L442-L447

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_l_Zgood_tie_a01d8ae7d9aa (what₂ : Rows.Data R) (h : NHyp H what₂)
    (lab : ∀ k, what₂.FT → Fin R.f → Polynomial (ZMod (H.g k)))
    (hlab : ∀ k σ v, (lab k σ v).Monic ∧ (lab k σ v).natDegree = R.r) :
    ∀ i x, x ∈ (ndL H what₂ h lab hlab).Zgood i ↔
      x ∈ Formalism.MainNotions.N.ZgoodN (ndL H what₂ h lab hlab) (nautL H what₂ h lab hlab) i := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«l_Zgood_tie» := P2M_Formalism_BasicNotions_Examples__NZ_l_Zgood_tie_a01d8ae7d9aa
