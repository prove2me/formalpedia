-- Prove2me | Theorems.hex_b8.hex_26.Thm_GlobalTheory_HoweAdelic_TrivSup_exists_coatom_of_finiteLength
-- name    : GlobalTheory.HoweAdelic.TrivSup.exists_coatom_of_finiteLength
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:53:23.700478+00:00
-- url     : https://prove2.me/theorems/b82631dd-4acb-5c2b-ba23-f3b2fc070163
-- title:
--   Triv Sup: exists coatom of finite Length
-- statement:
--   The Triv Sup construction uses the exists coatom of finite Length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoatomOfFiniteLength.lean#L25-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoatomOfFiniteLength.lean#L25-L34

import Mathlib
import Definitions.hex_47.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocSubSB
import Definitions.hex_37.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoatomOfFiniteLength
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.WeilM GlobalTheory.HoweAdelic
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.HoweAdelic GlobalTheory.HoweAdelic.TrivSup

theorem GlobalTheory.HoweAdelic.TrivSup.exists_coatom_of_finiteLength {H T : Type} [Group H] [AddCommGroup T] [Module ℂ T] (Θ : Representation ℂ H T)
    (hf : IsFiniteLength (MonoidAlgebra ℂ H) Θ.asModule) (S : Subrepresentation Θ) (hS : S ≠ ⊤) :
    ∃ C : Subrepresentation Θ, IsCoatom C ∧ S ≤ C := by sorry
