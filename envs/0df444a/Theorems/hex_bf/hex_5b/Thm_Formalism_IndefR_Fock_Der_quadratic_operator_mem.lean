-- Prove2me | Theorems.hex_bf.hex_5b.Thm_Formalism_IndefR_Fock_Der_quadratic_operator_mem
-- name    : Formalism.IndefR.Fock.Der.quadratic_operator_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:30:44.598099+00:00
-- url     : https://prove2.me/theorems/bf5bc212-b9b9-5e4e-a8b5-94ef88db4317
-- title:
--   Der: quadratic operator mem
-- statement:
--   The Der construction uses the quadratic operator mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/QuadraticOperatorPureTensor.lean#L273-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/QuadraticOperatorPureTensor.lean#L273-L275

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

theorem Formalism.IndefR.Fock.Der.quadratic_operator_mem [DecidableEq (FVar D m n)] (h : IsCCR Sm aP aM) (τ : D.what₂.Tau) (N : Fin m × Fin n → Fin m × Fin n → ℂ)
    {F : Mx D m n → ℂ} (hF : F ∈ Sm) : q1Op aP τ N F ∈ Sm := by sorry
