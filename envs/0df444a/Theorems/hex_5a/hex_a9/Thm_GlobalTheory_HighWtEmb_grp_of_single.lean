-- Prove2me | Theorems.hex_5a.hex_a9.Thm_GlobalTheory_HighWtEmb_grp_of_single
-- name    : GlobalTheory.HighWtEmb.grp_of_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:10:07.683904+00:00
-- url     : https://prove2.me/theorems/5aa9ae17-58de-5062-badc-ce270db6855e
-- title:
--   High Wt Emb: grp of single
-- statement:
--   The High Wt Emb construction uses the grp of single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMatrixCoefficientPolySimpleSubquotient.lean#L219-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMatrixCoefficientPolySimpleSubquotient.lean#L219-L256

import Mathlib
import Definitions.hex_75.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockSub
import Definitions.hex_0f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDualWeylWeightProjector
import Definitions.hex_34.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApplyCoefEqZeroOfCol
import Definitions.hex_7c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMatrixCoefficientPolySimpleSubquotient
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_13.hex_35.Thm_Formalism_FourierDecayAlt_P_Dual_alg
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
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
omit hc

theorem GlobalTheory.HighWtEmb.grp_of_single (P : Gm →+ MvPolynomial (BVar N ι) k)
    (h : ∀ τ (g : GL (Fin N) O) z, P (grpA O N lam (Pi.mulSingle τ g) • z) = blockSub k N
      (fun σ => ((((Pi.mulSingle τ g : ι → GL (Fin N) O) σ)⁻¹ : GL (Fin N) O) : Matrix (Fin N) (Fin N) O).map (algebraMap O k)) (P z))
    (g : ι → GL (Fin N) O) (z : Gm) : P (grpA O N lam g • z) = blockSub k N
      (fun σ => (((g σ)⁻¹ : GL (Fin N) O) : Matrix (Fin N) (Fin N) O).map (algebraMap O k)) (P z) := by sorry
