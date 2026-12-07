-- Prove2me | Theorems.hex_86.hex_81.Thm_GlobalTheory_RgGu_sum_map_fst_ms
-- name    : GlobalTheory.RgGu.sum_map_fst_ms
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:25:51.558275+00:00
-- url     : https://prove2.me/theorems/86811e68-72e8-53b6-b88f-51e7f24f3494
-- title:
--   Rg Gu: sum map fst ms
-- statement:
--   The Rg Gu construction uses the sum map fst ms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/GenericUnlinkedGL/Realize.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/GenericUnlinkedGL/Realize.lean#L22-L24

import Mathlib
import Definitions.hex_3f.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_UnlinkedRealize
import Definitions.hex_c7.hex_d1.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_UnlinkedIrreducibility_LUnlinkedIrrOfHeredity
import Definitions.hex_f5.hex_9f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GeometricSplitting_Imports
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_96.hex_20.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_WhittakerHeredity_Replay
import Definitions.hex_59.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnlinkedLayersHoldStatement
import Definitions.hex_c9.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSegmentRepresentationStatement
import Definitions.hex_a6.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentGenericOfJacquetNuPairStatement
import Definitions.hex_0c.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerHeredityGenericProductStatement
import Definitions.hex_ac.hex_61.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_1a.hex_ed.Def_GroundTheory_PAdicHodge_AInfGalois
import Definitions.hex_ab.hex_79.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_Realize
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_87.hex_bd.Thm_GroundTheory_Automorphic_ContragredientTranspose_ContCoeff_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
open GlobalTheory GlobalTheory.RgGu
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.RgGu.sum_map_fst_ms (Δ : Segment k) : (Δ.ms.map Sigma.fst).sum = Δ.deg := by sorry
