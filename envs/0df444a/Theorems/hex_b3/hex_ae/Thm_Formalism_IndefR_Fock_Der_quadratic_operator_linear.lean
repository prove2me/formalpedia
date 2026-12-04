-- Prove2me | Theorems.hex_b3.hex_ae.Thm_Formalism_IndefR_Fock_Der_quadratic_operator_linear
-- name    : Formalism.IndefR.Fock.Der.quadratic_operator_linear
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:31:00.295484+00:00
-- url     : https://prove2.me/theorems/b3ae1c57-d8da-5208-bdc5-a78423b7773f
-- title:
--   Der: quadratic operator linear
-- statement:
--   The Der construction uses the quadratic operator linear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/QuadraticOperatorPureTensor.lean#L277-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/QuadraticOperatorPureTensor.lean#L277-L283

import Definitions.hex_c7.hex_59.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_NormDeltaLowOfFockDeltaLow
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_06.hex_7a.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_QuadraticOperatorPureTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix MeasureTheory
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Der
open Formalism.IndefR.Fock.Sk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.IndefR.Fock.Alg Formalism.IndefR.Fock.CCR
variable {m n : ℕ}
variable {Sm : Set (Mx D m n → ℂ)} {aP aM : FVar D m n → (Mx D m n → ℂ) → (Mx D m n → ℂ)}

theorem Formalism.IndefR.Fock.Der.quadratic_operator_linear [DecidableEq (FVar D m n)] (h : IsCCR Sm aP aM) (τ : D.what₂.Tau)
    (N : Fin m × Fin n → Fin m × Fin n → ℂ) {f g : Mx D m n → ℂ} (hf : f ∈ Sm) (hg : g ∈ Sm) (c : ℂ) :
    q1Op aP τ N (f + c • g) = q1Op aP τ N f + c • q1Op aP τ N g := by sorry
