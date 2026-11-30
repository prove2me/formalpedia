-- Prove2me | Theorems.hex_9f.hex_df.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_Ring_algHom_coe
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.S9.Ring.algHom_coe
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:10:36.225598+00:00
-- url     : https://prove2.me/theorems/9fdf53dc-0440-46c1-bb8f-ce778f6e5de2
-- title:
--   Ring: alg Hom coe
-- statement:
--   The Ring construction uses the alg Hom coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/EqZeroOfPowDvd.lean#L78-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/EqZeroOfPowDvd.lean#L78-L85

import Mathlib
import Definitions.hex_51.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqZeroOfPowDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.Ring
open Polynomial
variable {K : Type} [Field K]

theorem Formalism.MainNotions.RamifiedCoefficientChains.S9.Ring.algHom_coe {O A : Type} [CommRing O] [CommRing A] [Algebra O A]
    (φ : PowerSeries O →ₐ[O] A) (r : O[X]) :
    φ (r : PowerSeries O) = Polynomial.aeval (φ PowerSeries.X) r := by sorry
