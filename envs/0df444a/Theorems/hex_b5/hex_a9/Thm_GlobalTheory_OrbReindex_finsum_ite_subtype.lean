-- Prove2me | Theorems.hex_b5.hex_a9.Thm_GlobalTheory_OrbReindex_finsum_ite_subtype
-- name    : GlobalTheory.OrbReindex.finsum_ite_subtype
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T19:03:51.263001+00:00
-- url     : https://prove2.me/theorems/b5a9f2d2-24e0-5157-91c7-e2044022ee47
-- title:
--   Orb Reindex: finsum ite subtype
-- statement:
--   The Orb Reindex construction uses the finsum ite subtype property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitalIntegralEqWeightedLatticeOrbitCount.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitalIntegralEqWeightedLatticeOrbitCount.lean#L50-L53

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
open GlobalTheory.UnitLemma

theorem GlobalTheory.OrbReindex.finsum_ite_subtype {α : Type*} (p : α → Prop) (c : α → ℂ) :
    (∑ᶠ q, if p q then c q else 0) = ∑ᶠ s : {q // p q}, c s.1 := by sorry
