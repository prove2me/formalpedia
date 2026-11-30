-- Prove2me | Theorems.hex_ce.hex_7d.Thm_GroundTheory_Arith_Etale_openInclLE_left
-- name    : GroundTheory.Arith.Etale.openInclLE_left
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T00:05:40.799871+00:00
-- url     : https://prove2.me/theorems/ce7dacf0-db3e-4728-93c2-fcf5c159665a
-- title:
--   Etale: open Incl LE left
-- statement:
--   The Etale construction uses the open Incl LE left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/EtaleCompletion/QcohZariski.lean#L94-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/EtaleCompletion/QcohZariski.lean#L94-L95

import Mathlib
import Definitions.hex_49.hex_e3.Def_GroundTheory_ArithmeticGeometry_EtaleCompletion_QcohPresheaf
import Definitions.hex_d5.hex_88.Def_GroundTheory_ArithmeticGeometry_EtaleCompletion_QcohZariski
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Etale
open CategoryTheory Limits Opposite AlgebraicGeometry
universe u
variable {X : Scheme.{u}} (F : X.Modules) (U : X.Etale)

theorem GroundTheory.Arith.Etale.openInclLE_left {O' O : U.left.Opens} (h : O' ≤ O) :
    (openInclLE U h).left = U.left.homOfLE h := by sorry

attribute [defeq] GroundTheory.Arith.Etale.openInclLE_left
