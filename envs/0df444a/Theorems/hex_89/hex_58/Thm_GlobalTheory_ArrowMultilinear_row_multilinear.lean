-- Prove2me | Theorems.hex_89.hex_58.Thm_GlobalTheory_ArrowMultilinear_row_multilinear
-- name    : GlobalTheory.ArrowMultilinear.row_multilinear
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:48:03.472475+00:00
-- url     : https://prove2.me/theorems/895809aa-ae8c-56b8-b8ec-5cac2299b38b
-- title:
--   Arrow Multilinear: row multilinear
-- statement:
--   The Arrow Multilinear construction uses the row multilinear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsMultilinearColumnRowKernelPairing.lean#L133-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsMultilinearColumnRowKernelPairing.lean#L133-L148

import Mathlib
import Definitions.hex_bc.hex_89.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowShiftTheta
import Definitions.hex_64.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpecialisedUniversalSeriesEqTwistedThetaSeries
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_4d.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsMultilinearColumnRowKernelPairing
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
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.LastVertexInv
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory GlobalTheory.ArrowMultilinear
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
variable {W : G.Weil} {U : Set T}

theorem GlobalTheory.ArrowMultilinear.row_multilinear (S : GridChoice W U) (y : ∀ i, FinPt G (.grid i D.R.m))
    (F₀ : VV ℂ (listedWt G (.grid 0 D.R.m))) :
    ∃ M : MultilinearMap ℂ (fun i : Fin D.R.m => thSub W (.chi i D.R.m : Pair T)) (VV ℂ (wt G (.grid D.R.m D.R.m))),
      ∀ gs, M gs =
        rowMapV S (fun i => (gs i : WO (G.pS (.chi i D.R.m : Pair T)) (G.pT (.chi i D.R.m : Pair T)) → ℂ)) y F₀ := by sorry
