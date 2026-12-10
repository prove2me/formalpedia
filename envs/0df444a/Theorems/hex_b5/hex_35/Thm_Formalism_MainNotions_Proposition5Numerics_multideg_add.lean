-- Prove2me | Theorems.hex_b5.hex_35.Thm_Formalism_MainNotions_Proposition5Numerics_multideg_add
-- name    : Formalism.MainNotions.Proposition5Numerics.multideg_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T20:43:22.091966+00:00
-- url     : https://prove2.me/theorems/b535bd6f-200c-58af-9157-81b9df76d175
-- title:
--   Proposition5 Numerics: multideg add
-- statement:
--   The Proposition5 Numerics construction uses the multideg add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MemSupportSumMonomial.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MemSupportSumMonomial.lean#L17-L18

import Definitions.hex_96.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ValLamOfSubset
import Definitions.hex_48.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MemSupportSumMonomial
import Theorems.hex_2c.hex_61.Thm_Formalism_MainNotions_G_Joints_multideg_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G
variable {A : Type*} [CommRing A] {ι : Type*} {n : ℕ}

theorem Formalism.MainNotions.Proposition5Numerics.multideg_add (a b : ι × Fin n →₀ ℕ) (i : ι) : multideg (a + b) i = multideg a i + multideg b i := by sorry
