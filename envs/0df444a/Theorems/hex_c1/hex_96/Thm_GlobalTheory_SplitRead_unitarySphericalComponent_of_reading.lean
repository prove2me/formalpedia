-- Prove2me | Theorems.hex_c1.hex_96.Thm_GlobalTheory_SplitRead_unitarySphericalComponent_of_reading
-- name    : GlobalTheory.SplitRead.unitarySphericalComponent_of_reading
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:16:26.265628+00:00
-- url     : https://prove2.me/theorems/c196b1a6-d920-58c4-bfd8-9b2b5b2979a7
-- title:
--   Split Read: unitary Spherical Component of reading
-- statement:
--   The Split Read construction uses the unitary Spherical Component of reading property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnitarySphericalComponentOfReading.lean#L18-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnitarySphericalComponentOfReading.lean#L18-L37

import Mathlib
import Definitions.hex_2a.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsReadingLaws
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RpowNegLeNormOfComponent
import Definitions.hex_4c.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalRepGLExistsSatakeParametersStatement
import Definitions.hex_83.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsUnitarySphericalSatakeOfUnitarisableHasSatakeStatement
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsUnitarySphericalSatakeMultisetMapInvStatement
import Definitions.hex_dd.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitarySphericalComponentOfReading
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SplitRead
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain GlobalTheory.PRep GlobalTheory.SmGL
  GlobalTheory.SplitWeil GlobalTheory.RowTie
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem GlobalTheory.SplitRead.unitarySphericalComponent_of_reading : GlobalTheory.Published.BernsteinZelevinskyFiniteness →
    ∀ (R : Ranks) (H : Host R) (what₂ : Rows.Data R) (N : NData R H what₂) (A : NAut N) (T : WDTie N A)
      (S : Reading T), Laws S → RowUnit S → GlobalTheory.RowSatakeBound.UnitarySphericalComponent N A := by sorry
