-- Prove2me | Theorems.hex_65.hex_f7.Thm_GlobalTheory_GoodOpenFree_exists_free_away
-- name    : GlobalTheory.GoodOpenFree.exists_free_away
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:36:59.687763+00:00
-- url     : https://prove2.me/theorems/65f7bf95-5fcb-5f66-bc88-7e8ca16f98fb
-- title:
--   Good Open Free: exists free away
-- statement:
--   The Good Open Free construction uses the exists free away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineFiniteCoverRefine.lean#L11-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineFiniteCoverRefine.lean#L11-L48

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_5e.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineFiniteCoverRefine
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b7.hex_af.Thm_GlobalTheory_exists_free_away

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.Twist
open GlobalTheory GlobalTheory.GoodOpenFree

theorem GlobalTheory.GoodOpenFree.exists_free_away {A M : Type} [CommRing A] [CommRing M] [IsDomain A] [IsDomain M]
    [IsNoetherianRing A] [Algebra A M] [Module.Finite A M]
    (hinj : Function.Injective (algebraMap A M)) (p : Ideal A) [p.IsPrime]
    (hic : IsIntegrallyClosed (Localization.AtPrime p))
    (hd : ringKrullDim (Localization.AtPrime p) ≤ 1) :
    ∃ g ∉ p, Module.Free (Localization.Away g) (LocalizedModule.Away g M) := by sorry
