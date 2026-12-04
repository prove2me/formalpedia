-- Prove2me | Theorems.hex_bc.hex_12.Thm_GlobalTheory_RowTest_isSBHalf_of_dvd
-- name    : GlobalTheory.RowTest.isSBHalf_of_dvd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:53:34.991374+00:00
-- url     : https://prove2.me/theorems/bc12802b-6ea9-50aa-816d-5b8e2ff61e87
-- title:
--   Row Test: is SBHalf of dvd
-- statement:
--   The Row Test construction uses the is SBHalf of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCosetExpansionExpDepth.lean#L68-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCosetExpansionExpDepth.lean#L68-L77

import Mathlib
import Definitions.hex_07.hex_76.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MemHalfCosetSelf
import Definitions.hex_e8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PadOneMemSecondBlockTriangular
import Definitions.hex_75.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddNsmulResidueAssoc
import Definitions.hex_3d.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCosetExpansionExpDepth
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj
open Formalism.L2.Host (HChar)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri FieldCond)
open GlobalTheory GlobalTheory.RowTest
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil}
variable {m n : ℕ}

theorem GlobalTheory.RowTest.isSBHalf_of_dvd {e : AE D} {Λ : AddSubgroup (Mx D m n)} {f : Mx D m n → ℂ} (h : IsSBHalf e Λ f) {K : ℕ}
    (hK : h.2.choose ∣ K) :
    (∀ x, f x ≠ 0 → IsHalf e x ∧ K • x ∈ Λ) ∧ ∀ u ∈ Λ, IsHalf e u → ∀ x, f (x + K • u) = f x := by sorry
