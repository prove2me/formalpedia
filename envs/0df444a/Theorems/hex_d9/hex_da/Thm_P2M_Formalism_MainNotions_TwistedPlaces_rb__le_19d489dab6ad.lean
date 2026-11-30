-- Prove2me | Theorems.hex_d9.hex_da.Thm_P2M_Formalism_MainNotions_TwistedPlaces_rb__le_19d489dab6ad
-- name    : P2M_Formalism_MainNotions_TwistedPlaces_rb__le_19d489dab6ad
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:40:28.43626+00:00
-- url     : https://prove2.me/theorems/d9dacd9a-61a1-5dbd-9a5f-a52115afd042
-- title:
--   P2 M Formalism Main Notions Twisted Places rb  le 19d489dab6ad: P2 M Formalism Main Notions Twisted Places rb  le 19d489dab6ad
-- statement:
--   The P2 M Formalism Main Notions Twisted Places rb  le 19d489dab6ad construction uses the P2 M Formalism Main Notions Twisted Places rb  le 19d489dab6ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L1344-L1354
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L1344-L1354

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

theorem P2M_Formalism_MainNotions_TwistedPlaces_rb__le_19d489dab6ad : (D.R.r : ℝ) * L.sc.b' ≤ D.R.m * L.sc.b := by sorry

alias «Formalism».«MainNotions».«TwistedPlaces».«rb'_le» := P2M_Formalism_MainNotions_TwistedPlaces_rb__le_19d489dab6ad
