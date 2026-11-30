-- Prove2me | Theorems.hex_cc.hex_78.Thm_GlobalTheory_SelFun_residue_smul_eq_zero
-- name    : GlobalTheory.SelFun.residue_smul_eq_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:49:23.058937+00:00
-- url     : https://prove2.me/theorems/cc785362-e709-5c5e-bad6-2e9b6490aa8f
-- title:
--   Sel Fun: residue smul eq zero
-- statement:
--   The Sel Fun construction uses the residue smul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTorsionModuleExtendingResidueMaps.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTorsionModuleExtendingResidueMaps.lean#L31-L33

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_70.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTorsionModuleExtendingResidueMaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.SelFun
open GlobalTheory GlobalTheory.SelFun

theorem GlobalTheory.SelFun.residue_smul_eq_zero {Λ : Type} [CommRing Λ] [IsLocalRing Λ] (x : Λ) (hx : x ∈ IsLocalRing.maximalIdeal Λ)
    (a : IsLocalRing.ResidueField Λ) : x • a = 0 := by sorry
