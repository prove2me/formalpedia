-- Prove2me | Theorems.hex_c5.hex_54.Thm_GlobalTheory_SmoothLift_Data_mono_i
-- name    : GlobalTheory.SmoothLift.Data.mono_i
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T08:22:36.514965+00:00
-- url     : https://prove2.me/theorems/c5542d2b-744d-5716-a6d9-dd877c6ad34c
-- title:
--   Data: mono i
-- statement:
--   The Data construction uses the mono i property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothSectionsMonoReductionAffineInf.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothSectionsMonoReductionAffineInf.lean#L20-L25

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_25.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothSectionsMonoReductionAffineInf
import Theorems.hex_c3.hex_7f.Thm_GlobalTheory_PDForm_Inhab_mono_i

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
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
open GlobalTheory GlobalTheory.SmoothLift

theorem GlobalTheory.SmoothLift.Data.mono_i (D : Data) : Mono D.i := by sorry
