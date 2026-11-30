-- Prove2me | Theorems.hex_9e.hex_0a.Thm_P2M_GlobalTheory_TorsionForm_TranslInv_setIntegral_add_right__0e39d49b4c4c
-- name    : P2M_GlobalTheory_TorsionForm_TranslInv_setIntegral_add_right__0e39d49b4c4c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:39:51.361053+00:00
-- url     : https://prove2.me/theorems/9e0a076f-7ebc-56e3-8c07-e3d10d1fd6c4
-- title:
--   P2 M Global Theory Torsion Form Transl Inv set Integral add right  0e39d49b4c4c: P2 M Global Theory Torsion Form Transl Inv set Integral add right  0e39d49b4c4c
-- statement:
--   The P2 M Global Theory Torsion Form Transl Inv set Integral add right  0e39d49b4c4c construction uses the P2 M Global Theory Torsion Form Transl Inv set Integral add right  0e39d49b4c4c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SetIntegralAddRight.lean#L57-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SetIntegralAddRight.lean#L57-L61

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_a8.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnCompPeriodTranslationStatement
import Definitions.hex_8f.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnSquarePeriodFunctionStatement
import Definitions.hex_11.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralAddRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.TranslInv
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}

theorem P2M_GlobalTheory_TorsionForm_TranslInv_setIntegral_add_right__0e39d49b4c4c {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] (D : Set (Fl g))
    (x : Fl g) (G : Fl g → F') :
    ∫ y in (· + x) ⁻¹' D, G (y + x) = ∫ y in D, G y := by sorry

alias «GlobalTheory».«TorsionForm».«TranslInv».«setIntegral_add_right'» := P2M_GlobalTheory_TorsionForm_TranslInv_setIntegral_add_right__0e39d49b4c4c
