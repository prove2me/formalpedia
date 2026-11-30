-- Prove2me | Theorems.hex_48.hex_cf.Thm_Formalism_MainNotions_N_Ln03_Pf_ConvolutionAlt_cv_map
-- name    : Formalism.MainNotions.N.Ln03.Pf.ConvolutionAlt.cv_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:22:12.786321+00:00
-- url     : https://prove2.me/theorems/48cfc4bb-fd50-407a-809e-f02708e5af42
-- title:
--   Convolution Alt: cv map
-- statement:
--   The Convolution Alt construction uses the cv map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/CvZeroTerm.lean#L49-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/CvZeroTerm.lean#L49-L56

import Mathlib
import Definitions.hex_7f.hex_d5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_CvZeroTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf Formalism.MainNotions.N.Ln03.Pf.ConvolutionAlt
open PowerSeries
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

theorem Formalism.MainNotions.N.Ln03.Pf.ConvolutionAlt.cv_map {M' : Type} [AddCommGroup M'] [Module R M'] (L : M →ₗ[R] M') (f : PowerSeries R) (g : ℤ → M)
    (m : ℤ) (hg : ∀ k < m, g k = 0) (k : ℤ) : L (cv f g k) = cv f (fun k => L (g k)) k := by sorry
