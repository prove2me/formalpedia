-- Prove2me | Theorems.hex_a8.hex_61.Thm_GlobalTheory_CobSymCoc_mvPowerSeriesMap_evalTwoGroups
-- name    : GlobalTheory.CobSymCoc.mvPowerSeriesMap_evalTwoGroups
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:28:04.65977+00:00
-- url     : https://prove2.me/theorems/a861df7b-883f-5a78-8d26-c495954976e0
-- title:
--   Cob Sym Coc: mv Power Series Map eval Two Groups
-- statement:
--   The Cob Sym Coc construction uses the mv Power Series Map eval Two Groups property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupLawCoboundarySymmCocycleMod.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupLawCoboundarySymmCocycleMod.lean#L18-L26

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_f5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundaryTwoCoboundaryOne
import Definitions.hex_cc.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstSubInStatement
import Definitions.hex_0a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundarySymmCocycleMod
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory
open GlobalTheory.CobSymCoc
open GlobalTheory.Katz.CobCob
variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ} {τ : Type}

theorem GlobalTheory.CobSymCoc.mvPowerSeriesMap_evalTwoGroups (φ : R →+* S) (c : MvPowerSeries (Fin d ⊕ Fin d) R)
    {u v : Fin d → MvPowerSeries τ R} (hu : ∀ i, constantCoeff (u i) = 0)
    (hv : ∀ i, constantCoeff (v i) = 0) :
    map φ (at2 c u v) = at2 (map φ c) (fun i => map φ (u i)) (fun i => map φ (v i)) := by sorry
