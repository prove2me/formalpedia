-- Prove2me | Theorems.hex_ba.hex_b5.Thm_GlobalTheory_SepRows_Good_levRow_sub
-- name    : GlobalTheory.SepRows.Good.levRow_sub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T21:22:14.886543+00:00
-- url     : https://prove2.me/theorems/bab548a1-cb30-5e42-a6ef-334aff1f6116
-- title:
--   Good: lev Row sub
-- statement:
--   The Good construction uses the lev Row sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GoodRowsPrincipalLevelAreRows.lean#L56-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GoodRowsPrincipalLevelAreRows.lean#L56-L67

import Mathlib
import Definitions.hex_d8.hex_55.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ParRowZero
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_69.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasColOfChoice
import Definitions.hex_6c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodRowsPrincipalLevelAreRows
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SepRows GlobalTheory.SepRows.Good
variable {D : D7} {T : Type}

theorem GlobalTheory.SepRows.Good.levRow_sub {L : LevCh D T} {μ0 : T} (hL : L.Is μ0) :
    (levRow L : Set (GA D (Yc D 0))) ⊆ levS _ (L.βY 0) (L.dat0 L.triv) := by sorry
