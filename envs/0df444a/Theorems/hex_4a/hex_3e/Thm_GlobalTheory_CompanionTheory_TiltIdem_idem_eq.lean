-- Prove2me | Theorems.hex_4a.hex_3e.Thm_GlobalTheory_CompanionTheory_TiltIdem_idem_eq
-- name    : GlobalTheory.CompanionTheory.TiltIdem.idem_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:44:52.02065+00:00
-- url     : https://prove2.me/theorems/4a3ea51b-8b5c-546b-9c1f-865d2639a04c
-- title:
--   Tilt Idem: idem eq
-- statement:
--   The Tilt Idem construction uses the idem eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsIdem.lean#L12-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsIdem.lean#L12-L26

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_31.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIdem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TiltIdem
variable {B R : Type} [CommRing B] [CommRing R]

theorem GlobalTheory.CompanionTheory.TiltIdem.idem_eq (i : B →* R)
    (hidem : ∀ e : R, IsIdempotentElem e → ∃! e₀ : B, IsIdempotentElem e₀ ∧ i e₀ = e)
    {x y : B} (hx : IsIdempotentElem x) (hy : IsIdempotentElem y)
    (h : ∀ p : PrimeSpectrum R, i x ∉ p.asIdeal ↔ i y ∉ p.asIdeal) : x = y := by sorry
