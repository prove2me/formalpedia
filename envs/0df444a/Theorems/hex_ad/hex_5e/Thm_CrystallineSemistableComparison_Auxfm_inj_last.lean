-- Prove2me | Theorems.hex_ad.hex_5e.Thm_CrystallineSemistableComparison_Auxfm_inj_last
-- name    : CrystallineSemistableComparison.Auxfm.inj_last
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:46:57.051664+00:00
-- url     : https://prove2.me/theorems/ad5e692c-41ee-5ce9-ad0f-3693fcd2df72
-- title:
--   Auxfm: inj last
-- statement:
--   The Auxfm construction uses the inj last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/DoubleComplexMapMemTotal.lean#L316-L331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/DoubleComplexMapMemTotal.lean#L316-L331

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

theorem CrystallineSemistableComparison.Auxfm.inj_last (φ : DCx.Hom K L (RingHom.id R)) (s : R) (n : ℕ) (hI : InjUpTo s ((φ.col n).mapH 0))
    (e : ∀ p q, K.X p q) (he : e ∈ K.T n) (hDe : K.D e = 0) (hS : Sup K n e) (hΦ : Φ φ e = 0) : s • e = 0 := by sorry
