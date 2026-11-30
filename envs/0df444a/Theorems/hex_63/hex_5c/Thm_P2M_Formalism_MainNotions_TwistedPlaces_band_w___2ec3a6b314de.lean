-- Prove2me | Theorems.hex_63.hex_5c.Thm_P2M_Formalism_MainNotions_TwistedPlaces_band_w___2ec3a6b314de
-- name    : P2M_Formalism_MainNotions_TwistedPlaces_band_w___2ec3a6b314de
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:40:34.285301+00:00
-- url     : https://prove2.me/theorems/635c0ffe-4a41-5614-8ebb-ca273fb19ebc
-- title:
--   P2 M Formalism Main Notions Twisted Places band w   2ec3a6b314de: P2 M Formalism Main Notions Twisted Places band w   2ec3a6b314de
-- statement:
--   The P2 M Formalism Main Notions Twisted Places band w   2ec3a6b314de construction uses the P2 M Formalism Main Notions Twisted Places band w   2ec3a6b314de property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L554-L582
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L554-L582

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

theorem P2M_Formalism_MainNotions_TwistedPlaces_band_w___2ec3a6b314de {l : ℕ} (hl : 2 * C ≤ l) (hl1 : 1 ≤ l) (hb : bandI L C l = 1) :
    L.sc.w'' D.R.n ≤ 4 * L.sc.b / l := by sorry

alias «Formalism».«MainNotions».«TwistedPlaces».«band_w''» := P2M_Formalism_MainNotions_TwistedPlaces_band_w___2ec3a6b314de
