-- Prove2me | Theorems.hex_77.hex_cb.Thm_GlobalTheory_RowTest_isLattice_pairs
-- name    : GlobalTheory.RowTest.isLattice_pairs
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:53:01.617592+00:00
-- url     : https://prove2.me/theorems/77cb2fc2-e839-5976-a9fa-878ad85f754b
-- title:
--   Row Test: is Lattice pairs
-- statement:
--   The Row Test construction uses the is Lattice pairs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCosetExpansionExpDepth.lean#L17-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCosetExpansionExpDepth.lean#L17-L30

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

theorem GlobalTheory.RowTest.isLattice_pairs {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} (G : GridData L sc) {μ₀ : T} (hL : L.Is μ₀)
    (t : T) (j : ℕ) (hj : j < D.R.m) :
      (Submodule.IsLattice D.host.E (G.latS (.top t j)) ∧ Submodule.IsLattice D.host.E (G.latT (.top t j))) ∧
      (Submodule.IsLattice D.host.E (G.latS (.chi j D.R.m)) ∧ Submodule.IsLattice D.host.E (G.latT (.chi j D.R.m))) := by sorry
