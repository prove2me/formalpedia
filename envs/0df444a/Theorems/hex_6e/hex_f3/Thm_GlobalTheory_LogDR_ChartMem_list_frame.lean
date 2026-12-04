-- Prove2me | Theorems.hex_6e.hex_f3.Thm_GlobalTheory_LogDR_ChartMem_list_frame
-- name    : GlobalTheory.LogDR.ChartMem.list_frame
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:51:35.780689+00:00
-- url     : https://prove2.me/theorems/6ef388e3-2467-5615-a740-b8f4dfb5f930
-- title:
--   Chart Mem: list frame
-- statement:
--   The Chart Mem construction uses the list frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemChartFormsIff.lean#L57-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemChartFormsIff.lean#L57-L63

import Mathlib
import Definitions.hex_a1.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEulerContraction
import Definitions.hex_30.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogDifferentialMulLogCoordinateWedgeStatement
import Definitions.hex_33.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemChartFormsIff
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogDR
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LogDR GlobalTheory.LogDR.ChartMem
variable {K : Type} [Field K]

theorem GlobalTheory.LogDR.ChartMem.list_frame {n : ℕ} (x : Fin n → Kˣ) (J : Finset (Fin n)) : ∀ l : List (Fin n),
    (l.map fun i => ExteriorAlgebra.ι K (frame x J i)).prod =
      (l.map (wt x J)).prod • (l.map fun i => ExteriorAlgebra.ι K (dlog (x i))).prod
  := by sorry
