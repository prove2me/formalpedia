-- Prove2me | Theorems.hex_68.hex_89.Thm_P2M_GlobalTheory_WtCont_grp_tprod__2763b298f079
-- name    : P2M_GlobalTheory_WtCont_grp_tprod__2763b298f079
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T11:08:33.618682+00:00
-- url     : https://prove2.me/theorems/688994ab-e5e7-5eb4-9ef6-b19706d8dba7
-- title:
--   P2 M Global Theory Wt Cont grp tprod  2763b298f079: P2 M Global Theory Wt Cont grp tprod  2763b298f079
-- statement:
--   The P2 M Global Theory Wt Cont grp tprod  2763b298f079 construction uses the P2 M Global Theory Wt Cont grp tprod  2763b298f079 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/WeightModuleFiniteContinuous.lean#L61-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/WeightModuleFiniteContinuous.lean#L61-L65

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_d7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSystemOf
import Definitions.hex_2a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalDegreeLeOfColW
import Definitions.hex_a7.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeightModuleFiniteContinuous
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DefU Formalism.BasicNotions Formalism.CohomologicalDescent.DepthNonnegative GlobalTheory.ExpFrame GlobalTheory.FrameAut
open scoped Topology
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GlobalTheory GlobalTheory.WtCont

theorem P2M_GlobalTheory_WtCont_grp_tprod__2763b298f079 (n : ℕ) {ι : Type} [DecidableEq ι] (mu : ι → ℕ → ℕ) (h : ι → GL (Fin n) ℂ)
    (x : ∀ τ, Formalism.GradedWeylDivisibility.dualWeyl ℂ n n (Formalism.CohomologicalDescent.LD.res n (mu τ))) :
    grp ℂ n mu h (PiTensorProduct.tprod ℂ x) =
      PiTensorProduct.tprod ℂ (fun τ => Formalism.UG.dualWeylRep ℂ n n _ (h τ) (x τ)) := by sorry

alias «GlobalTheory».«WtCont».«grp_tprod'» := P2M_GlobalTheory_WtCont_grp_tprod__2763b298f079
