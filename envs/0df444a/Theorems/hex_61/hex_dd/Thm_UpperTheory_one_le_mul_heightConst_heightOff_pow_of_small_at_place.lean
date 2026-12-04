-- Prove2me | Theorems.hex_61.hex_dd.Thm_UpperTheory_one_le_mul_heightConst_heightOff_pow_of_small_at_place
-- name    : UpperTheory.one_le_mul_heightConst_heightOff_pow_of_small_at_place
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:28:41.028283+00:00
-- url     : https://prove2.me/theorems/61dd8a27-2863-5eb0-8445-4957f3e5cfa6
-- title:
--   Upper Theory: one le mul height Const height Off pow of small at place
-- statement:
--   The Upper Theory construction uses the one le mul height Const height Off pow of small at place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/OneLeMulHeightConstHeightOffPowOfSmallAtPlace.lean#L24-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/OneLeMulHeightConstHeightOffPowOfSmallAtPlace.lean#L24-L77

import Definitions.hex_b6.hex_d7.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_EllipticityFromProductFormula
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_c8.hex_1b.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Places
import Definitions.hex_de.hex_d2.Def_Development_AutomorphicArithmetic_AdelicQuotients_OneLeMulHeightConstHeightOffPowOfSmallAtPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Global GroundTheory.Global.SemiLocal GroundTheory.Global.AdeleBaseChange
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.Tf.Geo
open scoped NumberField.AdeleRing

theorem UpperTheory.one_le_mul_heightConst_heightOff_pow_of_small_at_place :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n : ℕ) (q : HeightOneSpectrum (𝓞 F)) (w₀ : PlacesOver E q) (g : AdelicGLn.AdelicGL E n) (a : E) (ε : ℝ), a ≠ 0 →
        (∀ w : InfinitePlace E, ‖algebraMap E w.Completion a‖ ≤ (max 1 (n : ℝ) * AutomorphicForm.locHeight (infAt w g)) ^ n) →
        (∀ w : HeightOneSpectrum (𝓞 E), ‖algebraMap E (w.adicCompletion E) a‖ ≤ AutomorphicForm.locHeight (finAt w g) ^ n) →
        (∀ w : PlacesOver E q, ‖algebraMap E (w.1.adicCompletion E) a‖ ≤ 1) →
        ‖algebraMap E (w₀.1.adicCompletion E) a‖ ≤ ε →
        1 ≤ ε * (AutomorphicForm.heightConst E n * heightOff q g) ^ n := by sorry
