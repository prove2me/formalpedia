-- Prove2me | Theorems.hex_b0.hex_66.Thm_GlobalTheory_UCls_Det_hermA_tmul
-- name    : GlobalTheory.UCls.Det.hermA_tmul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:56:15.09381+00:00
-- url     : https://prove2.me/theorems/b06629f9-f2a2-4d87-9e7e-6b1d9cce6962
-- title:
--   Det: herm A tmul
-- statement:
--   The Det construction uses the herm A tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisAutMemAdelicCompletionIntegral.lean#L172-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisAutMemAdelicCompletionIntegral.lean#L172-L175

import Mathlib
import Definitions.hex_a1.hex_a7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DefiniteBound
import Definitions.hex_fa.hex_54.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_SmulBasisMemHatIff
import Definitions.hex_83.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ZeroMemLatOf
import Definitions.hex_dc.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisAutMemAdelicCompletionIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.AdLat GlobalTheory.UCls ReciprocityTheory.ChartRestriction.G.FD
open scoped TensorProduct nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.UCls GlobalTheory.UCls.Det
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}

theorem GlobalTheory.UCls.Det.hermA_tmul (c : E ≃ₐ[F] E) (G : Matrix (Fin n) (Fin n) E) (s t : FiniteAdeleRing (𝓞 F) F)
    (x y : Fin n → E) : hermA c G (fun i => s ⊗ₜ x i) (fun i => t ⊗ₜ y i)
      = (s * t) ⊗ₜ ∑ a, ∑ b, x a * G a b * c (y b) := by sorry
