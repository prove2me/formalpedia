-- Prove2me | Theorems.hex_79.hex_94.Thm_P2M_GlobalTheory_ShFam_GalRelab_powerset_map__32a811bbc2e0
-- name    : P2M_GlobalTheory_ShFam_GalRelab_powerset_map__32a811bbc2e0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:36:15.427764+00:00
-- url     : https://prove2.me/theorems/7994fcd7-7298-5544-b8c5-be290e50b684
-- title:
--   P2 M Global Theory Sh Fam Gal Relab powerset map  32a811bbc2e0: P2 M Global Theory Sh Fam Gal Relab powerset map  32a811bbc2e0
-- statement:
--   The P2 M Global Theory Sh Fam Gal Relab powerset map  32a811bbc2e0 construction uses the P2 M Global Theory Sh Fam Gal Relab powerset map  32a811bbc2e0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticDegreeMetsRoot.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticDegreeMetsRoot.lean#L33-L37

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_ab.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisTwistCompatibleModelStatement
import Definitions.hex_d1.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisTwistLevelModelStatement
import Definitions.hex_6f.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeMetsRoot
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagPoly GlobalTheory.FlagAr Filter Topology
open CategoryTheory
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.GalRelab

theorem P2M_GlobalTheory_ShFam_GalRelab_powerset_map__32a811bbc2e0 {α β : Type} (f : α → β) (s : Multiset α) :
    (s.map f).powerset = s.powerset.map (Multiset.map f) := by sorry

alias «GlobalTheory».«ShFam».«GalRelab».«powerset_map'» := P2M_GlobalTheory_ShFam_GalRelab_powerset_map__32a811bbc2e0
