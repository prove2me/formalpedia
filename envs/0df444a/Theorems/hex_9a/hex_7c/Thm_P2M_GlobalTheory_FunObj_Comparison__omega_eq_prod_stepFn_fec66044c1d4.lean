-- Prove2me | Theorems.hex_9a.hex_7c.Thm_P2M_GlobalTheory_FunObj_Comparison__omega_eq_prod_stepFn_fec66044c1d4
-- name    : P2M_GlobalTheory_FunObj_Comparison__omega_eq_prod_stepFn_fec66044c1d4
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:31:22.04756+00:00
-- url     : https://prove2.me/theorems/9a7c466a-f39b-5814-98c3-ece527aa6da0
-- title:
--   P2 M Global Theory Fun Obj Comparison  omega eq prod step Fn fec66044c1d4: P2 M Global Theory Fun Obj Comparison  omega eq prod step Fn fec66044c1d4
-- statement:
--   The P2 M Global Theory Fun Obj Comparison  omega eq prod step Fn fec66044c1d4 construction uses the P2 M Global Theory Fun Obj Comparison  omega eq prod step Fn fec66044c1d4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalBlockDetBlockTriangular.lean#L570-L589
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalBlockDetBlockTriangular.lean#L570-L589

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_c4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesApart
import Definitions.hex_a0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHatMxHomLatIff
import Definitions.hex_61.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IterPrincipalSpec
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.Comparison₂
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
variable (G : GridData L sc) (t : T) (w : Pl D.host.E)
open Classical

theorem P2M_GlobalTheory_FunObj_Comparison__omega_eq_prod_stepFn_fec66044c1d4 {μ₀ : T} (hL : L.Is μ₀) {j a b : ℕ} (hj : j < D.R.m) (ha : a = D.R.r + j * D.R.t)
    (hb : b = D.R.r + (j + 1) * D.R.t) (hr : D.R.r ≤ a) (N : Matrix (Fin b) (Fin a) (EAf D)) (hN : IsIntM N) :
    omegaG (Formalism.IndefR.Lev.datY a D.R.r D.R.t j hr L.Pg (L.Q t) L.triv L.chi (L.xiR t) .B) (L.chi (j + 1))
        (fun PP => redM PP N) * omegaQ (L.Q t) D.R.r (L.xiR t) 1 (fun PP => redM PP N) =
      ∏ w ∈ L.Pg ∪ L.Q t, stepFn L t w j ((N.map (cpt (D := D) w)).submatrix (ixOf G t w hb) (ixOf G t w ha)) := by sorry

alias «GlobalTheory».«FunObj».«Comparison₂».«omega_eq_prod_stepFn» := P2M_GlobalTheory_FunObj_Comparison__omega_eq_prod_stepFn_fec66044c1d4
