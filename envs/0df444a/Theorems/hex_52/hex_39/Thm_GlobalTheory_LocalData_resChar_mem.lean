-- Prove2me | Theorems.hex_52.hex_39.Thm_GlobalTheory_LocalData_resChar_mem
-- name    : GlobalTheory.LocalData.resChar_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:03:13.838067+00:00
-- url     : https://prove2.me/theorems/52398d76-4a05-49b0-b8a2-2bd2ae6099e0
-- title:
--   Local Data: res Char mem
-- statement:
--   The Local Data construction uses the res Char mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsContinuousPadic.lean#L187-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsContinuousPadic.lean#L187-L189

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Theorems.hex_9d.hex_d9.Thm_Formalism_BasicNotions_resChar_mem
import Theorems.hex_50.hex_cc.Thm_Formalism_MainNotions_J_resChar_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.S.Loc NumberField IsDedekindDomain ValuativeRel Topology Filter
open scoped TensorProduct
open GlobalTheory GlobalTheory.LocalData
variable {F : Type} [Field F] [NumberField F] (p : HeightOneSpectrum (𝓞 F))

theorem GlobalTheory.LocalData.resChar_mem : ((resChar p : ℕ) : 𝓞 F) ∈ p.asIdeal := by sorry
