-- Prove2me | Theorems.hex_4d.hex_05.Thm_Kyprianou_Ch05_regularVariationRatioFromNormalised
-- name    : Kyprianou.Ch05.regularVariationRatioFromNormalised
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:44:09.569245+00:00
-- url     : https://prove2.me/theorems/4d05f245-6d4e-5c85-b2fa-ea1ebd6f7fbc
-- title:
--   Normalised asymptotic implies the ratio at every positive scale
-- statement:
--   Normalised asymptotic implies the ratio at every positive scale
-- source:
--   Kyprianou (2006), Theorem 5.13, Abelian direction.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.regularVariationRatioFromNormalised
    (F L : Real → Real) (p D : Real) (l : Filter Real)
    (hD : 0 < D)
    (he : ∀ᶠ x in l, 0 < x)
    (hL : ∀ x : Real, 0 < x → 0 < L x)
    (hScale : ∀ a : Real, 0 < a → Tendsto (fun x => a*x) l l)
    (hSlow : ∀ a : Real, 0 < a → Tendsto (fun x => L (a*x)/L x) l (nhds 1))
    (h : Tendsto (fun x => F x/(x^p*L x/D)) l (nhds 1))
    (a : Real) (ha : 0 < a) :
    Tendsto (fun x => F (a*x)/F x) l (nhds (a^p)) := by sorry
