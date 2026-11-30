-- Prove2me | Theorems.hex_72.hex_da.Thm_HsVirial_integrable_hardSphereNBC_indicator
-- name    : HsVirial.integrable_hardSphereNBC_indicator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:30:37.612455+00:00
-- url     : https://prove2.me/theorems/72da24a9-cb87-54b4-935a-0723fe6d8f76
-- title:
--   Hs Virial: integrable hard Sphere NBC indicator
-- statement:
--   The Hs Virial construction uses the integrable hard Sphere NBC indicator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L378-L387
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L378-L387

import Definitions.hex_e8.hex_d4.Def_MayerNBC
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Definitions.hex_42.hex_d1.Def_HardSphereNBC
set_option autoImplicit true
open HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.integrable_hardSphereNBC_indicator {k d : Nat} [NeZero k]
    (T : Finset (Sym2 (Fin k))) :
    Integrable
      ((nbcRegion (V := Fin k)
        (hardSphereActiveExact (k := k) (d := d)) T).indicator
        (fun _ : HardSphereConfiguration k d => (1 : ℝ)))
      (volume : Measure (HardSphereConfiguration k d)) := by sorry
