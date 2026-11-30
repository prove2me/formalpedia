-- Prove2me | Theorems.hex_b1.hex_84.Thm_CrystallineSemistableComparison_KummerTwistLemmas_comap_surj_of_lift
-- name    : CrystallineSemistableComparison.KummerTwistLemmas.comap_surj_of_lift
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:08:40.061137+00:00
-- url     : https://prove2.me/theorems/b1849b21-3781-5be6-ba3a-1110249bcddb
-- title:
--   Kummer Twist Lemmas: comap surj of lift
-- statement:
--   The Kummer Twist Lemmas construction uses the comap surj of lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/BocksteinSheafHomotopy/ComapSurjOfLift.lean#L14-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/BocksteinSheafHomotopy/ComapSurjOfLift.lean#L14-L25

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d7.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_ComapSurjOfLift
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
open CategoryTheory Limits AlgebraicGeometry Opposite Polynomial
open CrystallineSemistableComparison CrystallineSemistableComparison.KummerTwistLemmas
open GlobalTheory.EtC

theorem CrystallineSemistableComparison.KummerTwistLemmas.comap_surj_of_lift {A S : Type} [CommRing A] [CommRing S] [Algebra A S]
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (ψ : A →+* K), ∃ χ : S →+* K, χ.comp (algebraMap A S) = ψ) :
    Function.Surjective (PrimeSpectrum.comap (algebraMap A S)) := by sorry
