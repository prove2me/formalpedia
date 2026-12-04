-- Prove2me | Theorems.hex_a3.hex_4e.Thm_GlobalTheory_PsCo_PcEF_PhysicalTorus_tor_ne
-- name    : GlobalTheory.PsCo.PcEF.PhysicalTorus.tor_ne
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:41:45.045594+00:00
-- url     : https://prove2.me/theorems/a34e9641-582e-5611-9b20-71cb665bb432
-- title:
--   Physical Torus: tor ne
-- statement:
--   The Physical Torus construction uses the tor ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointDetOnCompactTorus.lean#L36-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointDetOnCompactTorus.lean#L36-L36

import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_2c.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VdmSplit
import Definitions.hex_e5.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointDetOnCompactTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PsCo.PcEG
noncomputable section
open Finset ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF GlobalTheory.PsCo.PcEF.PhysicalTorus
variable {n : ℕ}

theorem GlobalTheory.PsCo.PcEF.PhysicalTorus.tor_ne (θ : Fin n → ℝ) (a : Fin n) : tor θ a ≠ 0 := by sorry
