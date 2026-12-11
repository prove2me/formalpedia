-- Prove2me | Theorems.hex_80.hex_4e.Thm_GlobalTheory_FrameCongApprox_intAt_of_val_le
-- name    : GlobalTheory.FrameCongApprox.intAt_of_val_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T16:55:31.86182+00:00
-- url     : https://prove2.me/theorems/804e76b6-d4a5-573c-9278-12e9d18d995d
-- title:
--   Frame Cong Approx: int At of val le
-- statement:
--   The Frame Cong Approx construction uses the int At of val le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsVectorSameCouplingCosetAllBadPrimes.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsVectorSameCouplingCosetAllBadPrimes.lean#L13-L15

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_cf.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsVectorSameCouplingCosetAllBadPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FrameCongApprox
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.FrameCongApprox.intAt_of_val_le {P : HeightOneSpectrum (𝓞 E)} {a : E} (h : P.valuation E a ≤ 1) : IntAt P a := by sorry
