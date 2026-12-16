-- Prove2me | Theorems.hex_7e.hex_93.Thm_GlobalTheory_TwU_CongTwo_intAt_inv_mul_of_nearAt
-- name    : GlobalTheory.TwU.CongTwo.intAt_inv_mul_of_nearAt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T14:46:33.681273+00:00
-- url     : https://prove2.me/theorems/7e93b4af-9bff-56c7-8aee-4734d1e2b7ae
-- title:
--   Cong Two: int At inv mul of near At
-- statement:
--   The Cong Two construction uses the int At inv mul of near At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RationalApproximationsDifferByCongruentToOne.lean#L82-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RationalApproximationsDifferByCongruentToOne.lean#L82-L146

import Mathlib
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
import Definitions.hex_cd.hex_a0.Def_Formalism_LocalToGlobal_Columns_QthExistsBound
import Definitions.hex_46.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RationalApproximationsDifferByCongruentToOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.CongTwo
open NumberField IsDedekindDomain Matrix Formalism.L2.Col
open Formalism.L2.DIV (AfE)
open scoped TensorProduct

theorem GlobalTheory.TwU.CongTwo.intAt_inv_mul_of_nearAt {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ}
    (P : HeightOneSpectrum (𝓞 E)) (n : ℕ) (x : GL (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) (g₁ g₂ : GL (Fin N) E) :
    0 < n → NearAt P n x g₁ → NearAt P n x g₂ → ∀ a b : Fin N,
      IntAt P ((((qOf P : ℕ) : E) ^ n)⁻¹ * (((g₁⁻¹ * g₂ : GL (Fin N) E) : Matrix (Fin N) (Fin N) E) - 1) a b) := by sorry
