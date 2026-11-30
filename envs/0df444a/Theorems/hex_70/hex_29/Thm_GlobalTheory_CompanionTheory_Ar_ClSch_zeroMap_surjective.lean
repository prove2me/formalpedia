-- Prove2me | Theorems.hex_70.hex_29.Thm_GlobalTheory_CompanionTheory_Ar_ClSch_zeroMap_surjective
-- name    : GlobalTheory.CompanionTheory.Ar.ClSch.zeroMap_surjective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:31:17.099196+00:00
-- url     : https://prove2.me/theorems/702922eb-62da-5583-9a91-cf6963449c64
-- title:
--   Cl Sch: zero Map surjective
-- statement:
--   The Cl Sch construction uses the zero Map surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsProperIntegralModel.lean#L374-L384
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsProperIntegralModel.lean#L374-L384

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_d5.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsProperIntegralModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ClSch
open Polynomial HomogeneousLocalization
variable {Ω : Type} [Field Ω] {o : Type} [CommRing o] [Algebra o Ω] {κ : Type} {x : κ → Ω}

theorem GlobalTheory.CompanionTheory.Ar.ClSch.zeroMap_surjective : Function.Surjective (zeroMap (o := o) (x := x)) := by sorry
