-- Prove2me | Theorems.hex_a8.hex_48.Thm_Formalism_MainNotions_PlaneGram_brDIG
-- name    : Formalism.MainNotions.PlaneGram.brDIG
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:30:56.603944+00:00
-- url     : https://prove2.me/theorems/a8488640-8608-5ef3-9dc9-fcd1c655396a
-- title:
--   Plane Gram: br DIG
-- statement:
--   The Plane Gram construction uses the br DIG property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/UnitLevelOne.lean#L42-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/UnitLevelOne.lean#L42-L151

import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_76.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_UnitLevelOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]

theorem Formalism.MainNotions.PlaneGram.brDIG [CharZero (G.KK O)] (D : Formalism.BasicNotions.D7) (S : G.UniformizedDVR p O) {n' : ℕ} (hG : G.AdmissibleDVR p n' O)
    (h5 : PlaneGramData.FactorialDigitSplitAtRing p O) : DIG (G.KK O) (vQ p S) p := by sorry
