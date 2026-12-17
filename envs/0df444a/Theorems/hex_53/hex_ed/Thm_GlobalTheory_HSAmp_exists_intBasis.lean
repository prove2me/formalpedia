-- Prove2me | Theorems.hex_53.hex_ed.Thm_GlobalTheory_HSAmp_exists_intBasis
-- name    : GlobalTheory.HSAmp.exists_intBasis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T17:14:19.019919+00:00
-- url     : https://prove2.me/theorems/53ed5a2d-3fa1-54bb-a34f-359d542abe6c
-- title:
--   HSAmp: exists int Basis
-- statement:
--   The HSAmp construction uses the exists int Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TendstoLogSectionCountChangeOfMetric.lean#L19-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TendstoLogSectionCountChangeOfMetric.lean#L19-L34

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_ad.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothVolumeDensityChartProjArithStatement
import Definitions.hex_8d.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupNormBallCountAsymptoticGramDeterminantStatement
import Definitions.hex_7d.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoLogDetGramChangeSemiPositiveMetricStatement
import Definitions.hex_2f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RaiseFirstWeightSectionsLociValuesNormsStatement
import Definitions.hex_f3.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoLogSectionCountChangeOfMetric
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSAmp
open GlobalTheory GlobalTheory.HSAmp

theorem GlobalTheory.HSAmp.exists_intBasis {K : Type} [Field K] [CharZero K] (Λ : AddSubgroup K) (hΛ : Λ.FG) :
    ∃ f : Fin (Module.finrank ℤ Λ) → K, LinearIndependent ℤ f ∧ AddSubgroup.closure (Set.range f) = Λ ∧
      ∀ i, f i ∈ Λ := by sorry
