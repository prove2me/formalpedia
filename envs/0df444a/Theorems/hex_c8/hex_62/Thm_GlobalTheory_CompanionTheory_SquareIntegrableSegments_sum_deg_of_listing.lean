-- Prove2me | Theorems.hex_c8.hex_62.Thm_GlobalTheory_CompanionTheory_SquareIntegrableSegments_sum_deg_of_listing
-- name    : GlobalTheory.CompanionTheory.SquareIntegrableSegments.sum_deg_of_listing
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T19:13:08.426827+00:00
-- url     : https://prove2.me/theorems/c862fc7f-05e5-5c81-a24a-291ac3665ea5
-- title:
--   Square Integrable Segments: sum deg of listing
-- statement:
--   The Square Integrable Segments construction uses the sum deg of listing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SquareIntegrableSingleSegment.lean#L52-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SquareIntegrableSingleSegment.lean#L52-L55

import Mathlib
import Definitions.hex_23.hex_cf.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanNecTemp
import Definitions.hex_b6.hex_e6.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_PropsCos
import Definitions.hex_8b.hex_b1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsExhaustionGL_80d5d41743c10de7
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_38.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnitPowTendstoZeroStatement
import Definitions.hex_19.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralCharacterNormEqPowStatement
import Definitions.hex_5f.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityPosOfSocleStatement
import Definitions.hex_35.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormLtOneOfPowTendstoZeroStatement
import Definitions.hex_09.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExponentLtOfPrecedesStatement
import Definitions.hex_ea.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralCharacterExistsStatement
import Definitions.hex_95.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdLeRevEqProdGe
import Definitions.hex_0a.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultisetAntitoneEnumeration
import Definitions.hex_d6.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightedAntitoneLastNonpos
import Definitions.hex_32.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SquareIntegrableSingleSegment
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SquareIntegrableSegments
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.SquareIntegrableSegments.sum_deg_of_listing {h : ℕ} {D : Fin h → Segment k} {𝔪 : Multiset (Segment k)}
    (hD : Finset.univ.val.map D = 𝔪) : ∑ i, (D i).deg = (𝔪.map Segment.deg).sum := by sorry
