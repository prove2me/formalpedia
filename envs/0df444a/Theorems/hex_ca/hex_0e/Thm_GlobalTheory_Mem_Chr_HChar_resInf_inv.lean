-- Prove2me | Theorems.hex_ca.hex_0e.Thm_GlobalTheory_Mem_Chr_HChar_resInf_inv
-- name    : GlobalTheory.Mem.Chr.HChar.resInf_inv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T03:38:54.474156+00:00
-- url     : https://prove2.me/theorems/ca0ee318-ce4c-562f-af28-62512183e8df
-- title:
--   HChar: res Inf inv
-- statement:
--   The HChar construction uses the res Inf inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsUnitaryOfOrder.lean#L326-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsUnitaryOfOrder.lean#L326-L328

import Mathlib
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_87.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ValuedAlgebraMapEqOne
import Definitions.hex_6f.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsUnitaryOfOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr
open Formalism.BasicNotions Formalism.FrobeniusOrbits
variable {L : Type} [Field L] [NumberField L] {F : Type} [Field F] [NumberField F] [Algebra F L]
open GlobalTheory.Mem.Chr.HChar

theorem GlobalTheory.Mem.Chr.HChar.resInf_inv (χ : HChar L) (w : InfinitePlace F) (k : Fˣ) :
    (χ⁻¹).resInf w k = (χ.resInf w k)⁻¹ := by sorry
