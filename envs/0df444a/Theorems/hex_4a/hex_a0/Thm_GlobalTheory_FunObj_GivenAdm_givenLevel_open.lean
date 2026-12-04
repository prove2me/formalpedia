-- Prove2me | Theorems.hex_4a.hex_a0.Thm_GlobalTheory_FunObj_GivenAdm_givenLevel_open
-- name    : GlobalTheory.FunObj.GivenAdm.givenLevel_open
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:15:15.296369+00:00
-- url     : https://prove2.me/theorems/4aa05175-f235-5200-a4a6-3303d0066593
-- title:
--   Given Adm: given Level open
-- statement:
--   The Given Adm construction uses the given Level open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnderMemAndPlaceAboveEqOfMem.lean#L447-L456
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnderMemAndPlaceAboveEqOfMem.lean#L447-L456

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_b4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderMemAndPlaceAboveEqOfMem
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.GivenAdm
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw
  GlobalTheory.FunObj.borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {μ₀ : T}
variable {G : GridData L sc} {t : T} {w : Pl D.host.E}
variable (B : Frames G) (Φ : G.Datum)

theorem GlobalTheory.FunObj.GivenAdm.givenLevel_open (hL : L.Is μ₀) (hw : w ∈ locPl G t) (X : ℕ × ℕ) :
    IsOpen (givenLevel G t w X : Set (GL (Fin ((locGrid G t w).rank X)) (Kw w))) ∧ givenLevel G t w X ≤ KO (Kw w) _ := by sorry
