-- Prove2me | Theorems.hex_52.hex_7c.Thm_GlobalTheory_MuInfType_continuous_single
-- name    : GlobalTheory.MuInfType.continuous_single
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:34:12.656655+00:00
-- url     : https://prove2.me/theorems/527cf3bf-bf00-596e-a60f-0f029ce6f99b
-- title:
--   Mu Inf Type: continuous single
-- statement:
--   The Mu Inf Type construction uses the continuous single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InfinityTypeUnitaryHeckeCharCMRestrictingToEta.lean#L64-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InfinityTypeUnitaryHeckeCharCMRestrictingToEta.lean#L64-L67

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_24.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIdeleMemNsUnits
import Definitions.hex_2a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryCharOfOpenSubgroupAndHom
import Definitions.hex_be.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CircleHomEqZpow
import Definitions.hex_45.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfinityTypeUnitaryHeckeCharCMRestrictingToEta
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open ReciprocityTheory.Neutral.Bridge.HCFR
open GlobalTheory GlobalTheory.MuInfType
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.MuInfType.continuous_single (v : InfinitePlace E) : Continuous (single v) := by sorry
