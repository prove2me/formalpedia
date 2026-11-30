-- Prove2me | Theorems.hex_a4.hex_e6.Thm_CrystallineSemistableComparison_Auxfm_surj_step
-- name    : CrystallineSemistableComparison.Auxfm.surj_step
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:46:52.713134+00:00
-- url     : https://prove2.me/theorems/a4e6becb-c917-5e81-ae58-5d3e10f12cbc
-- title:
--   Auxfm: surj step
-- statement:
--   The Auxfm construction uses the surj step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/DoubleComplexMapMemTotal.lean#L156-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/DoubleComplexMapMemTotal.lean#L156-L231

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
import Definitions.hex_7f.hex_60.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DoubleComplexMapMemTotal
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
open CrystallineSemistableComparison CrystallineSemistableComparison.Auxfm
variable {R : Type} [CommRing R] {K : DCx.{w} R} {L : DCx.{w'} R}

theorem CrystallineSemistableComparison.Auxfm.surj_step (φ : DCx.Hom K L (RingHom.id R)) (s : R) (k q : ℕ)
    (hS : SurjUpTo s ((φ.col k).mapH q)) (hI : InjUpTo s ((φ.col k).mapH (q + 1)))
    (y : ∀ p q, L.X p q) (hy : y ∈ L.T (k + q)) (hDy : L.D y = 0)
    (a : ∀ p q, K.X p q) (ha : a ∈ K.T (k + q)) (w : ∀ p q, L.X p q) (hw : w ∈ Bf L (k + q))
    (hr : Sup L k (s ^ (2 * k) • y - Φ φ a - w)) (hb : Sup K k (K.D a)) :
    ∃ a ∈ K.T (k + q), ∃ w ∈ Bf L (k + q),
      Sup L (k + 1) (s ^ (2 * (k + 1)) • y - Φ φ a - w) ∧ Sup K (k + 1) (K.D a) := by sorry
