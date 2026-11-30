-- Prove2me | Theorems.hex_b5.hex_d9.Thm_P2M_CrystallineSemistableComparison_CupAbs_mapH_cls__197573da0446
-- name    : P2M_CrystallineSemistableComparison_CupAbs_mapH_cls__197573da0446
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:12:50.559963+00:00
-- url     : https://prove2.me/theorems/b5d95b35-20d3-552a-92f0-d054bca32c51
-- title:
--   P2 M Crystalline Semistable Comparison Cup Abs map H cls  197573da0446: P2 M Crystalline Semistable Comparison Cup Abs map H cls  197573da0446
-- statement:
--   The P2 M Crystalline Semistable Comparison Cup Abs map H cls  197573da0446 construction uses the P2 M Crystalline Semistable Comparison Cup Abs map H cls  197573da0446 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/LimitBilinearCup/CupAbs.lean#L52-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/LimitBilinearCup/CupAbs.lean#L52-L56

import Mathlib
import Definitions.hex_79.hex_22.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_InstAddCommGroup
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_68.hex_e8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimitBilinearCup_CupAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open TensorProduct CategoryTheory
open CrystallineSemistableComparison CrystallineSemistableComparison.CupAbs
universe w₁ w₂ w₃ u₁ u₂ u₃

theorem P2M_CrystallineSemistableComparison_CupAbs_mapH_cls__197573da0446 {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {K : Cx.{w₁} R} {L : Cx.{w₂} R'}
    (φ : Cx.Hom K L σ) (n : ℕ) (a : K.X n) (ha : K.d n a = 0) (b : L.X n) (hb : L.d n b = 0) (e : φ.f n a = b) :
    φ.mapH n (K.cls a ha) = L.cls b hb := by sorry

alias «CrystallineSemistableComparison».«CupAbs».«mapH_cls'» := P2M_CrystallineSemistableComparison_CupAbs_mapH_cls__197573da0446
