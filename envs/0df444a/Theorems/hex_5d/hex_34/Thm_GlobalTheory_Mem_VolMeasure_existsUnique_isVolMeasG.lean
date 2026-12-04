-- Prove2me | Theorems.hex_5d.hex_34.Thm_GlobalTheory_Mem_VolMeasure_existsUnique_isVolMeasG
-- name    : GlobalTheory.Mem.VolMeasure.existsUnique_isVolMeasG
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T07:58:29.298608+00:00
-- url     : https://prove2.me/theorems/5d34cdf4-9ef4-52fd-8c74-ea28bebfdc1a
-- title:
--   Vol Measure: exists Unique is Vol Meas G
-- statement:
--   The Vol Measure construction uses the exists Unique is Vol Meas G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsUniqueNormalizedHaarMeasureAdelicUnitary.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsUniqueNormalizedHaarMeasureAdelicUnitary.lean#L16-L22

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_d6.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsUnitaryAdelicVolumeMeasure
import Definitions.hex_1a.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSetPosFinite
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmTypeRestrictRealSubfieldInfinitePlaceBijective
import Definitions.hex_7a.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueNormalizedHaarMeasureAdelicUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.VolMeasure

theorem GlobalTheory.Mem.VolMeasure.existsUnique_isVolMeasG : ∀ (D : D7) (V : HSp D), V.SigOK →
    ∃! μ, IsVolMeasG D V (fun ρ => (V.sig (tauE D ρ)).1) (fun ρ => (V.sig (tauE D ρ)).2) μ := by sorry
