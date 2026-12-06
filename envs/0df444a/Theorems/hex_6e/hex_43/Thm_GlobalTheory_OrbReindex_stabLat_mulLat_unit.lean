-- Prove2me | Theorems.hex_6e.hex_43.Thm_GlobalTheory_OrbReindex_stabLat_mulLat_unit
-- name    : GlobalTheory.OrbReindex.stabLat_mulLat_unit
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T19:03:14.0077+00:00
-- url     : https://prove2.me/theorems/6e4380e9-48f9-5e45-9db0-9a57b4901ef5
-- title:
--   Orb Reindex: stab Lat mul Lat unit
-- statement:
--   The Orb Reindex construction uses the stab Lat mul Lat unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitalIntegralEqWeightedLatticeOrbitCount.lean#L20-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitalIntegralEqWeightedLatticeOrbitCount.lean#L20-L34

import Mathlib
import Definitions.hex_40.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusOfSpec
import Definitions.hex_ec.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralSummandGoodPlaceIndicator
import Definitions.hex_b2.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalIntegralEqWeightedLatticeOrbitCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT GlobalTheory.KapLat GlobalTheory.KapOrb
open scoped Classical
open GlobalTheory GlobalTheory.OrbReindex

theorem GlobalTheory.OrbReindex.stabLat_mulLat_unit {O A : Type} [CommRing O] [CommRing A] [Algebra O A] (t : Aˣ)
    (L : Submodule O A) :
    GlobalTheory.UnitLemma.stabLat O (GlobalTheory.UnitLemma.mulLat O (t : A) L) = GlobalTheory.UnitLemma.stabLat O L := by sorry
