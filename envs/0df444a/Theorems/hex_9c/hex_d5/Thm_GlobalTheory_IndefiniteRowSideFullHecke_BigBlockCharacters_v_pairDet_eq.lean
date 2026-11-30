-- Prove2me | Theorems.hex_9c.hex_d5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BigBlockCharacters_v_pairDet_eq
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.BigBlockCharacters.v_pairDet_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:59:51.843312+00:00
-- url     : https://prove2.me/theorems/9cd5b6d9-8593-5edc-a53e-2361757e949a
-- title:
--   Big Block Characters: v pair Det eq
-- statement:
--   The Big Block Characters construction uses the v pair Det eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/BigBlockCharacters.lean#L30-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/BigBlockCharacters.lean#L30-L61

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_d3.hex_e9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BigBlockCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.BigBlockCharacters
open NumberField IsDedekindDomain
open ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.FGDepth GlobalTheory.CharDepth GlobalTheory.FactorDepth
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {i d : ℕ}

theorem GlobalTheory.IndefiniteRowSideFullHecke.BigBlockCharacters.v_pairDet_eq {u w : Fin i → Fin d → C} (hu : IsSatFrame v u) (hw : IsFrameOf v u w)
    (l : Fin i → Fin d → C) : v (pairDet l w) = v (pairDet l u) := by sorry
