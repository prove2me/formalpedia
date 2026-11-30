-- Prove2me | Theorems.hex_a9.hex_5b.Thm_CrystallineSemistableComparison_P_mapH_comp
-- name    : CrystallineSemistableComparison.P.mapH_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:13:16.141133+00:00
-- url     : https://prove2.me/theorems/a95b1433-b29e-55ac-9651-2cf970b1f550
-- title:
--   P: map H comp
-- statement:
--   The P construction uses the map H comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/MapHComp.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/MapHComp.lean#L18-L21

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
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

theorem CrystallineSemistableComparison.P.mapH_comp : ∀ {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {σ : R →+* R'} {σ' : R' →+* R''} {σ'' : R →+* R''} [RingHomCompTriple σ σ' σ''] {K : Cx.{w} R} {L : Cx.{w'} R'} {M : Cx.{w''} R''} (φ : Cx.Hom K L σ) (ψ : Cx.Hom L M σ') (n : ℕ) (x : K.H n), (φ.comp ψ : Cx.Hom K M σ'').mapH n x = ψ.mapH n (φ.mapH n x) := by sorry
