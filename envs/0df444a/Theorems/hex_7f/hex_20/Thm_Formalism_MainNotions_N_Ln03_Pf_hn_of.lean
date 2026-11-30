-- Prove2me | Theorems.hex_7f.hex_20.Thm_Formalism_MainNotions_N_Ln03_Pf_hn_of
-- name    : Formalism.MainNotions.N.Ln03.Pf.hn_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:07:28.520536+00:00
-- url     : https://prove2.me/theorems/7f202253-6132-5952-9c30-91d853b77a29
-- title:
--   Pf: hn of
-- statement:
--   The Pf construction uses the hn of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfArcChoices.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfArcChoices.lean#L9-L12

import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExponentWindowSubsetShort
import Definitions.hex_56.hex_d5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfArcChoices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.MainNotions.WachCoordinates

theorem Formalism.MainNotions.N.Ln03.Pf.hn_of {n j : ℕ} {ty : ZMod n → LT} {cuts : Finset (ZMod n)} {arcLen : ZMod n → ℕ}
    (hCu : CutsOK n j ty cuts arcLen) {c : ZMod n} (hc : c ∈ (cutsOf hCu).cuts) :
    (cutsOf hCu).ell c ≤ n := by sorry
