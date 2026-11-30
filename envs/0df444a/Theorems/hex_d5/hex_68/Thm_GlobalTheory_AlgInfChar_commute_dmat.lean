-- Prove2me | Theorems.hex_d5.hex_68.Thm_GlobalTheory_AlgInfChar_commute_dmat
-- name    : GlobalTheory.AlgInfChar.commute_dmat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:06:41.341214+00:00
-- url     : https://prove2.me/theorems/d5680e40-46ff-53f5-9ae7-807622fae05c
-- title:
--   Alg Inf Char: commute dmat
-- statement:
--   The Alg Inf Char construction uses the commute dmat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualInfinitesimalCharacterRegular.lean#L514-L548
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DualInfinitesimalCharacterRegular.lean#L514-L548

import Mathlib
import Definitions.hex_b4.hex_8e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__WignerVanishingGL_a065ac49061e0780
import Definitions.hex_6c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualInfinitesimalCharacterRegular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Topology GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WignerGL
open GlobalTheory GlobalTheory.AlgInfChar
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable [IsTotallyComplex E]

theorem GlobalTheory.AlgInfChar.commute_dmat (Ξ : AlgRep E a) (Z : Matrix (Fin Ξ.d) (Fin Ξ.d) ℂ)
    (h : ∀ τ i j, Commute Z (dualE Ξ τ i j)) (X : Lie E a) : Commute Z (Ξ.dmat X)ᵀ := by sorry
