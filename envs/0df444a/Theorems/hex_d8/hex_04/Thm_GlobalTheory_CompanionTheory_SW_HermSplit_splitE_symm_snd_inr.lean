-- Prove2me | Theorems.hex_d8.hex_04.Thm_GlobalTheory_CompanionTheory_SW_HermSplit_splitE_symm_snd_inr
-- name    : GlobalTheory.CompanionTheory.SW.HermSplit.splitE_symm_snd_inr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:12:17.523279+00:00
-- url     : https://prove2.me/theorems/d804ea6d-0c54-5fb0-bcea-7127151d033b
-- title:
--   Herm Split: split E symm snd inr
-- statement:
--   The Herm Split construction uses the split E symm snd inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/CoordinateHomeomorphTensorProductMeasure.lean#L65-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/CoordinateHomeomorphTensorProductMeasure.lean#L65-L67

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_0c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneVectorCcOfSiegelWeil
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_27.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasureStatement
import Definitions.hex_cb.hex_89.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHomeomorphTensorProductMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.HermSplit

theorem GlobalTheory.CompanionTheory.SW.HermSplit.splitE_symm_snd_inr {R K : Type} {n : ℕ} (q : R × (Fin n → K) × Coords R K n) (p : Pairs n) :
    ((splitE R K n).symm q).2 (pairEquiv n (.inr p)) = q.2.2.2 p := by sorry
