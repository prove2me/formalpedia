-- Prove2me | Theorems.hex_56.hex_73.Thm_P2M_Formalism_MainNotions_TwistedPlaces_Lg_le_b__860562b5681a
-- name    : P2M_Formalism_MainNotions_TwistedPlaces_Lg_le_b__860562b5681a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:40:09.174457+00:00
-- url     : https://prove2.me/theorems/56731772-eeb2-5aa0-914c-0093aae32a61
-- title:
--   P2 M Formalism Main Notions Twisted Places Lg le b  860562b5681a: P2 M Formalism Main Notions Twisted Places Lg le b  860562b5681a
-- statement:
--   The P2 M Formalism Main Notions Twisted Places Lg le b  860562b5681a construction uses the P2 M Formalism Main Notions Twisted Places Lg le b  860562b5681a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L1055-L1056
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L1055-L1056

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

theorem P2M_Formalism_MainNotions_TwistedPlaces_Lg_le_b__860562b5681a : large₂ L ≤ L.sc.b' := by sorry

alias «Formalism».«MainNotions».«TwistedPlaces».«Lg_le_b'» := P2M_Formalism_MainNotions_TwistedPlaces_Lg_le_b__860562b5681a
