-- Prove2me | Theorems.hex_d1.hex_1f.Thm_CrystallineSemistableComparison_Auxff_cxmap
-- name    : CrystallineSemistableComparison.Auxff.cxmap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:26:14.748131+00:00
-- url     : https://prove2.me/theorems/d11fc2d5-c434-5c0d-8779-9e0b4087e9c4
-- title:
--   Auxff: cxmap
-- statement:
--   The Auxff construction uses the cxmap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/TotPairing.lean#L211-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/TotPairing.lean#L211-L225

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_f8.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TotalComplexPairingSign
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.Auxff
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.CH

theorem CrystallineSemistableComparison.Auxff.cxmap {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {K : Cx.{w} R} {L : Cx.{w'} R} {M : Cx.{w''} R}
    {K' : Cx.{t} R'} {L' : Cx.{t'} R'} {M' : Cx.{u} R'} (P : CxPairing K L M) (Q : CxPairing K' L' M')
    (a : Cx.Hom K K' σ) (b : Cx.Hom L L' σ) (c : Cx.Hom M M' σ)
    (hc : ∀ {p q n : ℕ} (h : p + q = n) x y, c.f n (P.μ h x y) = Q.μ h (a.f p x) (b.f q y))
    {p q n : ℕ} (h : p + q = n) (x : K.H p) (y : L.H q) :
    c.mapH n (P.cup h x y) = Q.cup h (a.mapH p x) (b.mapH q y) := by sorry
