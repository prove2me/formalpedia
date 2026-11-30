-- Prove2me | Theorems.hex_af.hex_c4.Thm_Kyprianou_Ch05_densityPowerEnvelopeIntegrable
-- name    : Kyprianou.Ch05.densityPowerEnvelopeIntegrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:27:19.489472+00:00
-- url     : https://prove2.me/theorems/afc4c0cc-b0c5-45fb-a467-23f1941b72ce
-- title:
--   Integrability of the density power envelope
-- statement:
--   Integrability of the density power envelope
-- source:
--   Kyprianou (2006), Theorems 5.13–5.15, Abelian implications.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch05
set_option autoImplicit false

theorem Kyprianou.Ch05.densityPowerEnvelopeIntegrable
    (q C : Real) (hq : q < 1) :
    IntegrableOn (fun y : Real => C*y^(-q)) (Ioc 0 1) := by sorry
