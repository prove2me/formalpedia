-- Prove2me | Theorems.hex_ab.hex_d6.Thm_P2M_CrystallineSemistableComparison_CechClassBoundaries_mapH_cls__6915a647022c
-- name    : P2M_CrystallineSemistableComparison_CechClassBoundaries_mapH_cls__6915a647022c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:08:23.726147+00:00
-- url     : https://prove2.me/theorems/abd620b4-0746-5fbf-adea-bd7078ff3f94
-- title:
--   P2 M Crystalline Semistable Comparison Cech Class Boundaries map H cls  6915a647022c: P2 M Crystalline Semistable Comparison Cech Class Boundaries map H cls  6915a647022c
-- statement:
--   The P2 M Crystalline Semistable Comparison Cech Class Boundaries map H cls  6915a647022c construction uses the P2 M Crystalline Semistable Comparison Cech Class Boundaries map H cls  6915a647022c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/MemBoundariesZeroIff.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/MemBoundariesZeroIff.lean#L47-L49

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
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
open CrystallineSemistableComparison CrystallineSemistableComparison.CechClassBoundaries
variable {R : Type} [CommRing R]

theorem P2M_CrystallineSemistableComparison_CechClassBoundaries_mapH_cls__6915a647022c {R' : Type} [CommRing R'] {σ : R →+* R'} {K : Cx.{w} R} {L : Cx.{w'} R'}
    (φ : Cx.Hom K L σ) {n : ℕ} (a : K.X n) (ha : K.d n a = 0) (hb : L.d n (φ.f n a) = 0) :
    φ.mapH n (K.cls a ha) = L.cls (φ.f n a) hb := by sorry

alias «CrystallineSemistableComparison».«CechClassBoundaries».«mapH_cls'» := P2M_CrystallineSemistableComparison_CechClassBoundaries_mapH_cls__6915a647022c
