-- Prove2me | Theorems.hex_64.hex_71.Thm_GlobalTheory_IntTerm_Relevant_mul
-- name    : GlobalTheory.IntTerm.Relevant.mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T14:22:03.824223+00:00
-- url     : https://prove2.me/theorems/64719202-cc46-5246-96fa-8c89ebd22b74
-- title:
--   Relevant: mul
-- statement:
--   The Relevant construction uses the mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PrimInIffSubsingleton.lean#L108-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PrimInIffSubsingleton.lean#L108-L111

import Mathlib
import Definitions.hex_83.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MulVecMemLatMap
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_f9.hex_4f.Thm_GlobalTheory_SgGlob_IsoRig_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm
variable {E : Type} [Field E]
variable {σ : E →+* E} {n r : ℕ} {J s Y : Matrix (Fin n) (Fin n) E} {P P' : Matrix (Fin n) (Fin (r + 1)) E}
  {u v A Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E}

theorem GlobalTheory.IntTerm.Relevant.mul (h : Relevant σ J P P') (hu : IsUp u) (hv : IsUp v) : Relevant σ J (P * u) (P' * v) := by sorry
