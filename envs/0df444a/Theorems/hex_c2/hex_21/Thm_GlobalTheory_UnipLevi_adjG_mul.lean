-- Prove2me | Theorems.hex_c2.hex_21.Thm_GlobalTheory_UnipLevi_adjG_mul
-- name    : GlobalTheory.UnipLevi.adjG_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:58:10.567758+00:00
-- url     : https://prove2.me/theorems/c2216c17-5e71-5112-a81c-dcf0ac0b20d3
-- title:
--   Unip Levi: adj G mul
-- statement:
--   The Unip Levi construction uses the adj G mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnipotentLeviMatrixActionIdentity.lean#L38-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnipotentLeviMatrixActionIdentity.lean#L38-L43

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_91.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentLeviMatrixActionIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.UnipLevi
open Formalism.UG
variable {R : Type} [CommRing R]
variable (s : R →+* R) {n : ℕ} (G Gi : Matrix (Fin n) (Fin n) R)

theorem GlobalTheory.UnipLevi.adjG_mul (hG1 : G * Gi = 1) (W₁ W₂ : Matrix (Fin n) (Fin n) R) :
    adjG s G Gi (W₁ * W₂) = adjG s G Gi W₂ * adjG s G Gi W₁ := by sorry
