-- Prove2me | Theorems.hex_6b.hex_f5.Thm_GlobalTheory_PosOneData_range_iff
-- name    : GlobalTheory.PosOneData.range_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T07:53:19.918402+00:00
-- url     : https://prove2.me/theorems/6bf5de9f-5ed8-55ae-953f-c3d539a96b92
-- title:
--   Pos One Data: range iff
-- statement:
--   The Pos One Data construction uses the range iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NonemptyBesselPeriodPositionOneData.lean#L65-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NonemptyBesselPeriodPositionOneData.lean#L65-L71

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_15.hex_2e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GSplit
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_1d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocallyCompactSecondCountableT2
import Definitions.hex_56.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsNormEqOfNcardPlacesOver
import Definitions.hex_5f.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ObjOnNarrowOfObjectsExist
import Definitions.hex_c4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartConjMem
import Definitions.hex_23.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyBesselPeriodPositionOneData
import Theorems.hex_ca.hex_1c.Thm_GlobalTheory_ObjExCompare_range_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PosOneData
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData
variable {R : Type} [CommRing R] {n : ℕ} {ε : R}

theorem GlobalTheory.PosOneData.range_iff {m : ℕ} (hε : ε * ε = ε) {M : Matrix (Fin n) (Fin m) R} {L : Matrix (Fin m) (Fin n) R} (h : L * M = 1)
    (x : Fin n → R) : (∃ y, ε • x = ε • M *ᵥ y) ↔ M *ᵥ (L *ᵥ (ε • x)) = ε • x := by sorry
