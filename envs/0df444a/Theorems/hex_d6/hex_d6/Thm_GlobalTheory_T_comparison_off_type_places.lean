-- Prove2me | Theorems.hex_d6.hex_d6.Thm_GlobalTheory_T_comparison_off_type_places
-- name    : GlobalTheory.T.comparison_off_type_places
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:11:10.36697+00:00
-- url     : https://prove2.me/theorems/d6d693cf-248b-5a3a-b039-431fa38e501f
-- title:
--   T: comparison off type places
-- statement:
--   The T construction uses the comparison off type places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComparisonOffTypePlacesStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComparisonOffTypePlacesStatement.lean#L8-L9

import Mathlib
import Definitions.hex_a7.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComparisonOffTypePlaces
import Definitions.hex_f0.hex_a9.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SingleIndexPlacesAreTwisted
import Definitions.hex_3b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComparisonOffTypePlacesStatement
import Theorems.hex_13.hex_35.Thm_Formalism_FourierDecayAlt_P_Dual_alg
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_71.hex_7e.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_laws
import Theorems.hex_df.hex_e8.Thm_GlobalTheory_EX_TieCore_used
import Theorems.hex_6d.hex_d6.Thm_GlobalTheory_HeckeParts_SphAt_full
import Theorems.hex_8c.hex_53.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BarTorsionGenerators_LongNoCommonZero_full
import Theorems.hex_1f.hex_dd.Thm_GlobalTheory_MemLoc_TateTwist_full
import Theorems.hex_a1.hex_1f.Thm_GlobalTheory_PowUnif_alg
import Theorems.hex_16.hex_92.Thm_GlobalTheory_Published_HeckeLAdicCharacter_full
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_PullInt_alg
import Theorems.hex_c6.hex_c1.Thm_GlobalTheory_SW_TensVac_laws
import Theorems.hex_4a.hex_18.Thm_GlobalTheory_ThetaMul_alg
import Theorems.hex_03.hex_15.Thm_GlobalTheory_UU_SymSec_alg
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_WCub_alg
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_ca.hex_f5.Thm_PI_TermsAtPtFiniteW_HeisW_alg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.IndefR.FWT
open GlobalTheory.BigTop GlobalTheory.BigOn
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.comparison_off_type_places : (AtRuns fun Fm x _ i p r h => ∀ v ∈ p.R.twPl, ∀ j, letI : Algebra (r.used v).full.J.Q.c.F (Fm.D x i).what₂.LL := p.alg; GlobalTheory.TraceClassRank.CompareOffOwn (T := (r.used v).full) (R := R2 p) (h.laws v).p (fw2 p) j (r.lev j) (F2 p).P0 (F2 p).ψ0⁻¹ 1 v (ownAt (Fm.D x i) v)) := by sorry
