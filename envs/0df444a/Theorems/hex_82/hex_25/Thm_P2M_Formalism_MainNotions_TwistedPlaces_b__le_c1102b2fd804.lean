-- Prove2me | Theorems.hex_82.hex_25.Thm_P2M_Formalism_MainNotions_TwistedPlaces_b__le_c1102b2fd804
-- name    : P2M_Formalism_MainNotions_TwistedPlaces_b__le_c1102b2fd804
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:40:21.32904+00:00
-- url     : https://prove2.me/theorems/8225ac28-1ff3-5d85-bf19-4525926fb3b3
-- title:
--   P2 M Formalism Main Notions Twisted Places b  le c1102b2fd804: P2 M Formalism Main Notions Twisted Places b  le c1102b2fd804
-- statement:
--   The P2 M Formalism Main Notions Twisted Places b  le c1102b2fd804 construction uses the P2 M Formalism Main Notions Twisted Places b  le c1102b2fd804 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L441-L451
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L441-L451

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

theorem P2M_Formalism_MainNotions_TwistedPlaces_b__le_c1102b2fd804 : L.sc.b' ≤ L.sc.b / 8 := by sorry

alias «Formalism».«MainNotions».«TwistedPlaces».«b'_le» := P2M_Formalism_MainNotions_TwistedPlaces_b__le_c1102b2fd804
