-- Prove2me | Theorems.hex_a1.hex_69.Thm_Formalism_MainNotions_LemmaBAlt_colStep_smul
-- name    : Formalism.MainNotions.LemmaBAlt.colStep_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:14:58.791963+00:00
-- url     : https://prove2.me/theorems/a1693fad-d26a-55cd-9051-54d5291effcf
-- title:
--   Lemma BAlt: col Step smul
-- statement:
--   The Lemma BAlt construction uses the col Step smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColumnKernelComponentsIntegral.lean#L201-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColumnKernelComponentsIntegral.lean#L201-L207

import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
import Definitions.hex_0e.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColumnKernelComponentsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {R R' : Type*} [CommRing R] [CommRing R'] {N k : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.colStep_smul (a : R) (c : ℤ) (hP hN : ℕ) (x : Fin k → R) (Kv : Finset (Fin k) → R) (J : Finset (Fin k)) :
    colStep c hP hN x (fun J => a * Kv J) J = a * colStep c hP hN x Kv J := by sorry
