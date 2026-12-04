-- Prove2me | Theorems.hex_4a.hex_01.Thm_GlobalTheory_TopStep_prH_sumE_symm
-- name    : GlobalTheory.TopStep.prH_sumE_symm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:49:32.356969+00:00
-- url     : https://prove2.me/theorems/4a019c7b-078d-5288-bca6-d458727cccae
-- title:
--   Top Step: pr H sum E symm
-- statement:
--   The Top Step construction uses the pr H sum E symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/RedPEqZeroOfDiv.lean#L330-L331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/RedPEqZeroOfDiv.lean#L330-L331

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.TopStep
variable {E : Type} [Field E] {N n : ℕ} (hN : N = n + 1)

theorem GlobalTheory.TopStep.prH_sumE_symm (g : Sp E n ≃ₗ[E] Sp E n) (t : Eˣ) (x : Sp E N) :
    prH E hN ((sumE hN g t).symm x) = g.symm (prH E hN x) := by sorry
