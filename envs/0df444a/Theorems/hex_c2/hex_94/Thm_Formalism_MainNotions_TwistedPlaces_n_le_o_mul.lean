-- Prove2me | Theorems.hex_c2.hex_94.Thm_Formalism_MainNotions_TwistedPlaces_n_le_o_mul
-- name    : Formalism.MainNotions.TwistedPlaces.n_le_o_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:39:07.334314+00:00
-- url     : https://prove2.me/theorems/c294cd80-8b20-5537-a4e3-e77fa1e3d8a5
-- title:
--   Twisted Places: n le o mul
-- statement:
--   The Twisted Places construction uses the n le o mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L716-L718
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L716-L718

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)
variable {C : ℝ} (hC : 0 < C) (P : ParameterChoice' D L) (hPar : ParametersPolynomiallyBounded L C P) (hL : Large L.sc.x L.sc.eps C)
include hC P hPar hL

theorem Formalism.MainNotions.TwistedPlaces.n_le_o_mul : (D.R.n : ℝ) ≤ D.R.o * ((2 ^ D.R.e : ℕ) : ℝ) := by sorry
