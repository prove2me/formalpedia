-- Prove2me | Theorems.hex_75.hex_c6.Thm_GlobalTheory_BottomNu_exists_heckeU_nu_inv
-- name    : GlobalTheory.BottomNu.exists_heckeU_nu_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:50:37.151851+00:00
-- url     : https://prove2.me/theorems/75c663a9-57cf-52cc-8e02-62718082af68
-- title:
--   Bottom Nu: exists hecke U nu inv
-- statement:
--   The Bottom Nu construction uses the exists hecke U nu inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHeckeUNuInv.lean#L25-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHeckeUNuInv.lean#L25-L57

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterIdeleCharacterMatchUnique
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_77.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfHCharN
import Definitions.hex_28.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatHeckeCharacterTrivialCongruentUnitsStatement
import Definitions.hex_c2.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterTrivialSubfieldKillsIdeleNormsStatement
import Definitions.hex_87.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterUnramifiedInertKillsUnitsStatement
import Definitions.hex_19.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomRanksSumLeTwoExponentAddCentreStatement
import Definitions.hex_24.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareNuInvHasInfinityTypeCmTypeStatement
import Definitions.hex_80.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareNuInvUnramifiedOverInertPrimeStatement
import Definitions.hex_fb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeUNuInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
open GlobalTheory GlobalTheory.BottomNu

theorem GlobalTheory.BottomNu.exists_heckeU_nu_inv : ∀ {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {μ₀ : T}, L.Is μ₀ → ∀ (G : GridData L sc) (i j : Fin D.R.m), ∃ χ : HeckeU D (botBig D i j + botSmall D i j), (∀ x, χ.f x = (nuH G μ₀ i j)⁻¹.1 (finIdl D x)) ∧ ∀ τ, ((botBig D i j + botSmall D i j : ℕ) : ℤ) ≤ χ.n τ := by sorry
