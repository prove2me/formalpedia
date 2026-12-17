-- Prove2me | Theorems.hex_c2.hex_22.Thm_GlobalTheory_BadPt_TwoLagr_det_gram
-- name    : GlobalTheory.BadPt.TwoLagr.det_gram
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:42:23.611662+00:00
-- url     : https://prove2.me/theorems/c222e54a-5b1f-5c0c-a700-24e17e3d5ac5
-- title:
--   Two Lagr: det gram
-- statement:
--   The Two Lagr construction uses the det gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedLatticeLagrangianSymplectic.lean#L150-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedLatticeLagrangianSymplectic.lean#L150-L163

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_6a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedLatticeLagrangianSymplectic
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_4d.hex_80.Thm_GlobalTheory_FlatLine_det_gram
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_bf.hex_cd.Thm_GlobalTheory_OneSpace_det_gram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.BadPt
open GlobalTheory.BadPt.TwoLagr
open Module
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type} [Field K] [Algebra R K]
  [IsFractionRing R K] {H : Type*} [AddCommGroup H] [Module K H] [Module R H] [IsScalarTower R K H]
  [Module.Finite K H] {β : LinearMap.BilinForm K H}
omit [Module.Finite K H]

theorem GlobalTheory.BadPt.TwoLagr.det_gram (hs : ∀ s w, β s w = - β w s) {n : ℕ} (e : Basis (Fin n ⊕ Fin n) K H)
    (h0 : ∀ i j, β (e (Sum.inl i)) (e (Sum.inl j)) = 0) :
    ((Equiv.Perm.sign (Equiv.sumComm (Fin n) (Fin n)) : ℤ) : K) * (LinearMap.BilinForm.toMatrix e β).det =
      (-1) ^ n * (blk β e).det ^ 2 := by sorry
