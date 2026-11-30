-- Prove2me | Theorems.hex_94.hex_8a.Thm_GlobalTheory_CompanionTheory_Ar_ClSch_mem_adjoin_iff_mem_range
-- name    : GlobalTheory.CompanionTheory.Ar.ClSch.mem_adjoin_iff_mem_range
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:31:27.842919+00:00
-- url     : https://prove2.me/theorems/948a13fa-d7ed-4fa8-bbcd-952b9b631359
-- title:
--   Cl Sch: mem adjoin iff mem range
-- statement:
--   The Cl Sch construction uses the mem adjoin iff mem range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsProperIntegralModel.lean#L272-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsProperIntegralModel.lean#L272-L306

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

theorem GlobalTheory.CompanionTheory.Ar.ClSch.mem_adjoin_iff_mem_range {c : κ} (hc : x c ≠ 0) (a : Ω) :
    a ∈ Algebra.adjoin o (Set.range fun j => x j / x c) ↔
      a ∈ (chartVal (coord c) (unit_coord (o := o) hc)).range := by sorry
