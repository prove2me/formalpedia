-- Prove2me | Theorems.hex_95.hex_ed.Thm_GlobalTheory_FirstRowShift_sb_std_row
-- name    : GlobalTheory.FirstRowShift.sb_std_row
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:33:39.827481+00:00
-- url     : https://prove2.me/theorems/95ed1007-a937-5bb0-b690-0e836f2c67fd
-- title:
--   First Row Shift: sb std row
-- statement:
--   The First Row Shift construction uses the sb std row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RowShift0Model.lean#L36-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RowShift0Model.lean#L36-L63

import Mathlib
import Definitions.hex_85.hex_c5.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_StepUnfold
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_83.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairPtsClasses
import Definitions.hex_af.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowMapVUpdateZero
import Definitions.hex_2c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProductFunctionTotalTensorInvariantLastArrows
import Definitions.hex_c7.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChiArrowPairMovesStandardVacuumByScalar
import Definitions.hex_14.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ActOMemLatOOfHat
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulAddOneSubInverse
import Definitions.hex_df.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowPt0InvMemStdLatIff
import Definitions.hex_ec.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowShift0Model
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.LastVertexMove GlobalTheory.LastVertexInv GlobalTheory.FirstRowVertex
open GlobalTheory GlobalTheory.FirstRowShift

theorem GlobalTheory.FirstRowShift.sb_std_row : ∀ {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil} {U : Set T} (S : GridChoice W U) {t : T} {e : AE D}, t ∈ U → IsIdemSum e (locPl G t) → ∀ i : Fin D.R.m,
    ∀ Φ : WO (G.pS (.chi i D.R.m : Pair T)) (G.pT (.chi i D.R.m : Pair T)) → ℂ,
      IsSBHalf e (latO (G.pS (.chi i D.R.m : Pair T)) (G.pT (.chi i D.R.m : Pair T)) (G.latS (.chi i D.R.m : Pair T) : Set _) (G.latT (.chi i D.R.m : Pair T) : Set _) fun _ => True) Φ →
      IsSBHalf e (stdLat S (.chi i D.R.m)) Φ := by sorry
