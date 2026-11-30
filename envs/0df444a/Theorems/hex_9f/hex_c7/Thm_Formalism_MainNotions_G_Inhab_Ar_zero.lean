-- Prove2me | Theorems.hex_9f.hex_c7.Thm_Formalism_MainNotions_G_Inhab_Ar_zero
-- name    : Formalism.MainNotions.G.Inhab.Ar_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:33:04.536887+00:00
-- url     : https://prove2.me/theorems/9fc7e5d1-8202-50a4-9f17-d50fa7d52642
-- title:
--   Inhab: Ar zero
-- statement:
--   The Inhab construction uses the Ar zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TensorLatticeBounds/DataLPa.lean#L117-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TensorLatticeBounds/DataLPa.lean#L117-L119

import Definitions.hex_90.hex_0d.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataForm
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_fa.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataLPa
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Inhab
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable (R K : Type) [CommRing R] [Field K] [Algebra R K]

theorem Formalism.MainNotions.G.Inhab.Ar_zero {n' m : ℕ} (r : ℕ) : Ar r (fun _ _ => 0 : Fin n' → Fin (m + 1) → ℤ) = 0 := by sorry
