-- Prove2me | Theorems.hex_c0.hex_26.Thm_GlobalTheory_HighWtEmb_stepT_proj
-- name    : GlobalTheory.HighWtEmb.stepT_proj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:04:30.226053+00:00
-- url     : https://prove2.me/theorems/c026c633-8d1f-5c9d-9398-83eb0ea1107a
-- title:
--   High Wt Emb: step T proj
-- statement:
--   The High Wt Emb construction uses the step T proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMatrixCoefficientPolySimpleSubquotient.lean#L120-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMatrixCoefficientPolySimpleSubquotient.lean#L120-L136

import Mathlib
import Definitions.hex_75.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockSub
import Definitions.hex_0f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDualWeylWeightProjector
import Definitions.hex_34.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApplyCoefEqZeroOfCol
import Definitions.hex_7c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMatrixCoefficientPolySimpleSubquotient
import Theorems.hex_13.hex_35.Thm_Formalism_FourierDecayAlt_P_Dual_alg
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_WCub_alg
import Theorems.hex_ca.hex_f5.Thm_PI_TermsAtPtFiniteW_HeisW_alg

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
open MvPolynomial Formalism.GradedWeylDivisibility GlobalTheory.HighWt GlobalTheory.ExpFrame Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LD
open GlobalTheory GlobalTheory.HighWtEmb
variable {O : Type} [CommRing O] {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {lam : ι → ℕ → ℕ}
  {k : Type} [CommRing k] [Algebra O k] {Gm : Type} [AddCommGroup Gm] [Module (alg O N lam) Gm]
variable (c : ι → (Fin N × Fin N →₀ ℕ) → alg O N lam)
variable (hc : ∀ τ m, (c τ m : Module.End O (NablaT O N lam)) = atN O N lam τ (coefEnd O N _ m))
include hc

theorem GlobalTheory.HighWtEmb.stepT_proj {τ : ι} {w : Fin N → ℕ} {ψ : Gm →+ MvPolynomial (BVar N ι) k} (h : Good c τ w ψ) (v : Fin N → ℕ) (z : Gm) :
    stepT c τ ψ (projA O N lam τ v • z) = weightedHomogeneousComponent (blockW N τ) v (stepT c τ ψ z) := by sorry
