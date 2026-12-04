-- Prove2me | Theorems.hex_d8.hex_85.Thm_GlobalTheory_InertLatIndex_inv_mulVec_conj
-- name    : GlobalTheory.InertLatIndex.inv_mulVec_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:54:51.461232+00:00
-- url     : https://prove2.me/theorems/d885618f-8c34-5f3a-94f6-ccdf80571fb8
-- title:
--   Inert Lat Index: inv mul Vec conj
-- statement:
--   The Inert Lat Index construction uses the inv mul Vec conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SelfDualLatticeIndexEqLocalUnitaryIndexAtInert.lean#L86-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SelfDualLatticeIndexEqLocalUnitaryIndexAtInert.lean#L86-L90

import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_7b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDeltaPsi
import Definitions.hex_49.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexTransferAlongProjection
import Definitions.hex_0b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelfDualLatticeIndexEqLocalUnitaryIndexAtInert
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
noncomputable section
open GlobalTheory GlobalTheory.InertLatIndex
open GlobalTheory.InertLoc Formalism.UG

theorem GlobalTheory.InertLatIndex.inv_mulVec_conj {K : Type} [Field K] {n : Type} [Fintype n] [DecidableEq n] (β g : GL n K) (w : n → K) :
    (β⁻¹).1 *ᵥ ((β.1 * g.1 * (β⁻¹).1) *ᵥ w) = g.1 *ᵥ ((β⁻¹).1 *ᵥ w) := by sorry
