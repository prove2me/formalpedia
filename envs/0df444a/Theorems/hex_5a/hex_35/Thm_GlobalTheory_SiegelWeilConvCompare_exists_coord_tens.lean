-- Prove2me | Theorems.hex_5a.hex_35.Thm_GlobalTheory_SiegelWeilConvCompare_exists_coord_tens
-- name    : GlobalTheory.SiegelWeilConvCompare.exists_coord_tens
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:30:23.038029+00:00
-- url     : https://prove2.me/theorems/5a35822e-7f6a-5e1e-bc08-eda58bc3ebc7
-- title:
--   Siegel Weil Conv Compare: exists coord tens
-- statement:
--   The Siegel Weil Conv Compare construction uses the exists coord tens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SiegelWeilUnitaryConvergentOfSiegelWeilConvergen.lean#L40-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SiegelWeilUnitaryConvergentOfSiegelWeilConvergen.lean#L40-L57

import Mathlib
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_3d.hex_ac.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_AdeleLC
import Definitions.hex_ad.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_SiegelWeilGramDensity
import Definitions.hex_1a.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNontrivialAdeleCharTrivialOnTotallyReal
import Definitions.hex_c2.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelWeilUnitaryConvergentOfSiegelWeilConvergen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain MeasureTheory Topology
open HeckeCharacterZeroLocus.SiegelWeilU
open GlobalTheory GlobalTheory.SiegelWeilConvCompare

theorem GlobalTheory.SiegelWeilConvCompare.exists_coord_tens (F E : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field E]
    [NumberField E] [Algebra F E] :
    ∃ (k : ℕ) (e : Ainf F ⊗[F] E ≃ₜ (Fin k → ℝ)), ∀ x y, e (x + y) = e x + e y := by sorry
