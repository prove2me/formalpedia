-- Prove2me | Theorems.hex_4d.hex_9c.Thm_GlobalTheory_HighWtEmb_exists_poly
-- name    : GlobalTheory.HighWtEmb.exists_poly
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:09:32.532493+00:00
-- url     : https://prove2.me/theorems/4d9c6071-da63-5f9a-96d1-cdd70cf1e6c1
-- title:
--   High Wt Emb: exists poly
-- statement:
--   The High Wt Emb construction uses the exists poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMatrixCoefficientPolySimpleSubquotient.lean#L189-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMatrixCoefficientPolySimpleSubquotient.lean#L189-L205

import Mathlib
import Definitions.hex_75.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockSub
import Definitions.hex_0f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDualWeylWeightProjector
import Definitions.hex_34.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApplyCoefEqZeroOfCol
import Definitions.hex_7c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMatrixCoefficientPolySimpleSubquotient
import Theorems.hex_13.hex_35.Thm_Formalism_FourierDecayAlt_P_Dual_alg
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_24.hex_9a.Thm_Formalism_MainNotions_LatticeVariant_Pack_eval
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_dc.hex_f2.Thm_GlobalTheory_CycTrace_exists_poly
import Theorems.hex_16.hex_c5.Thm_GlobalTheory_VolPoly_exists_poly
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

theorem GlobalTheory.HighWtEmb.exists_poly (w : ι → Fin N → ℕ) (ψ : Gm →+ MvPolynomial (BVar N ι) k) (h : ∀ τ, Good c τ (w τ) ψ) (hs : Semi O lam ψ)
    (s : Finset ι) : ∃ P : Gm →+ MvPolynomial (BVar N ι) k, Semi O lam P ∧
      (∀ z, eval (fun p : BVar N ι => if p.2.1 = p.2.2 then (1 : k) else 0) (P z) =
        eval (fun p : BVar N ι => if p.2.1 = p.2.2 then (1 : k) else 0) (ψ z)) ∧
      (∀ τ ∉ s, Good c τ (w τ) P) ∧ ∀ τ ∈ s, ∃ ψ', Good c τ (w τ) ψ' ∧ P = stepT c τ ψ' := by sorry
