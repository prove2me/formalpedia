-- Prove2me | Theorems.hex_6c.hex_73.Thm_GlobalTheory_ThmAUpper_Read_cond0_eq
-- name    : GlobalTheory.ThmAUpper.Read.cond0_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:12:33.907918+00:00
-- url     : https://prove2.me/theorems/6c732af6-eeb1-5554-91f8-7567b61b108a
-- title:
--   Read: cond0 eq
-- statement:
--   The Read construction uses the cond0 eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToricRatioFieldDataAbelian.lean#L73-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToricRatioFieldDataAbelian.lean#L73-L148

import Mathlib
import Definitions.hex_3b.hex_4f.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SizeAt
import Definitions.hex_a8.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TieTest
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_ea.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ToricSymbols
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_0f.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NuHTwisted
import Definitions.hex_ea.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsHeckeLOfHasInf
import Definitions.hex_c0.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConductorExponentAtPlaces
import Definitions.hex_3c.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightExceedsCenterBound
import Definitions.hex_04.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatCastMemBelow
import Definitions.hex_55.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricRatioFieldDataAbelian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.BigTop GlobalTheory.BigTop.Fun GlobalTheory.SqTop NumberField IsDedekindDomain
open GlobalTheory.FunObj.SqNum (nuH halfRank IsTor)
open GlobalTheory.CMVal GlobalTheory.HeckeGal
noncomputable section
open GlobalTheory GlobalTheory.ThmAUpper GlobalTheory.ThmAUpper.Read
open GlobalTheory.ChiGrid GlobalTheory.FunObj.SqNum GlobalTheory.ToricDenom

theorem GlobalTheory.ThmAUpper.Read.cond0_eq {D : D7} {T : Type} {Lc : Formalism.IndefR.Links.LevCh D T} {sc : GlobalTheory.ChiGrid.Consts} (G : GridData Lc sc)
    (hb : IsBaseCond (condF G.pl)) : GlobalTheory.LamTie.cond0 D.host (G.pl.w G.pl.v0) = condF G.pl := by sorry
