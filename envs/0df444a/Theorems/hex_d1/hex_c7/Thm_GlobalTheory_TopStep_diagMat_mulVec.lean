-- Prove2me | Theorems.hex_d1.hex_c7.Thm_GlobalTheory_TopStep_diagMat_mulVec
-- name    : GlobalTheory.TopStep.diagMat_mulVec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:46:32.230183+00:00
-- url     : https://prove2.me/theorems/d1c742f0-069f-5e8f-a5a6-4932cbd9528c
-- title:
--   Top Step: diag Mat mul Vec
-- statement:
--   The Top Step construction uses the diag Mat mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/RedPEqZeroOfDiv.lean#L383-L393
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/RedPEqZeroOfDiv.lean#L383-L393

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
variable [NumberField E] [StarRing E]
variable {P : HeightOneSpectrum (𝓞 E)}

theorem GlobalTheory.TopStep.diagMat_mulVec {κ : Type} [CommRing κ] (A : Matrix (Fin n) (Fin n) κ) (v : Fin N → κ) :
    (∀ i, (diagMat n N A).mulVec v (Br.iC hN i) = A.mulVec (fun j => v (Br.iC hN j)) i) ∧
      (diagMat n N A).mulVec v (Br.iL hN) = v (Br.iL hN) := by sorry
