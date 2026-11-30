-- Prove2me | Theorems.hex_b3.hex_d3.Thm_Formalism_MainNotions_N_Ln03_K8_finrank_grQ
-- name    : Formalism.MainNotions.N.Ln03.K8.finrank_grQ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T20:57:56.764797+00:00
-- url     : https://prove2.me/theorems/b3d3f713-0419-5efa-b538-5dfe4be903d0
-- title:
--   K8: finrank gr Q
-- statement:
--   The K8 construction uses the finrank gr Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/KerEqOfSpan.lean#L14-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/KerEqOfSpan.lean#L14-L111

import Mathlib
import Definitions.hex_df.hex_09.Def_Formalism_DistinguishedUnitIdeals_UnivPart
import Definitions.hex_aa.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_KerEqOfSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.K8
open Formalism.ExponentWindows

theorem Formalism.MainNotions.N.Ln03.K8.finrank_grQ {LL D : Type} [Field LL] [AddCommGroup D] [Module LL D] [FiniteDimensional LL D]
    (F : ℤ → Submodule LL D) (hF : IsFilt F) :
    FiniteDimensional LL (GrQ F) ∧ Module.finrank LL (GrQ F) = Module.finrank LL D := by sorry
