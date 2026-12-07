-- Prove2me | Theorems.hex_d0.hex_b2.Thm_GlobalTheory_ThmAUpper_Read_exists_pow_of_two_emb
-- name    : GlobalTheory.ThmAUpper.Read.exists_pow_of_two_emb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:16:52.687946+00:00
-- url     : https://prove2.me/theorems/d0b24b0f-e2e0-545f-95c5-b5bef6cabc0d
-- title:
--   Read: exists pow of two emb
-- statement:
--   The Read construction uses the exists pow of two emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToricRatioFieldDataAbelian.lean#L21-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToricRatioFieldDataAbelian.lean#L21-L44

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

theorem GlobalTheory.ThmAUpper.Read.exists_pow_of_two_emb {L K : Type} [Field L] [Field K] (f g : L →+* K) {l : ℕ} (hl : l.Prime) (n : ℕ) :
    ∃ c : ℤ, IsCoprime c (l : ℤ) ∧ ∀ y : L, y ^ (l ^ n) = 1 → g y = f y ^ c := by sorry
