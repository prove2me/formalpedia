-- Prove2me | Theorems.hex_49.hex_27.Thm_GlobalTheory_HeckeFin_continuous_unitPart
-- name    : GlobalTheory.HeckeFin.continuous_unitPart
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:59:27.355477+00:00
-- url     : https://prove2.me/theorems/4927730b-eaff-5b82-a630-3028ace459c9
-- title:
--   Hecke Fin: continuous unit Part
-- statement:
--   The Hecke Fin construction uses the continuous unit Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeCharFiniteOrderUnitIdele.lean#L75-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeCharFiniteOrderUnitIdele.lean#L75-L78

import Mathlib
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_49.hex_65.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InfDiagMulFinPartI
import Definitions.hex_d2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharFiniteOrderUnitIdele
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeFin
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
variable {L : Type} [Field L] [NumberField L]

theorem GlobalTheory.HeckeFin.continuous_unitPart (χ : HChar L) : Continuous (unitPart χ) := by sorry
