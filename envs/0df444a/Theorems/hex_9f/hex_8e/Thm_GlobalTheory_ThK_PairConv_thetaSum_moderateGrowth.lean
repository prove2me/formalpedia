-- Prove2me | Theorems.hex_9f.hex_8e.Thm_GlobalTheory_ThK_PairConv_thetaSum_moderateGrowth
-- name    : GlobalTheory.ThK.PairConv.thetaSum_moderateGrowth
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:49:12.634847+00:00
-- url     : https://prove2.me/theorems/9f8e7846-3110-576f-99b3-343890e0fc2c
-- title:
--   Pair Conv: theta Sum moderate Growth
-- statement:
--   The Pair Conv construction uses the theta Sum moderate Growth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxSymplecticHermitianSkew.lean#L41-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxSymplecticHermitianSkew.lean#L41-L52

import Mathlib
import Definitions.hex_db.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocFieldLP
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_fb.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaModerateGrowth
import Definitions.hex_b3.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmissibleFormAdelicThetaSum
import Definitions.hex_d9.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepRationalDarbouxFixesThetaDistributionStatement
import Definitions.hex_c2.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLeftInvariantDual
import Definitions.hex_ee.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianTwistToHermitian
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_09.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxSymplecticHermitianSkew
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.LiftPair
open scoped Matrix TensorProduct NNReal
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PairConv
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.PairConv.thetaSum_moderateGrowth (hcm : IsCMExt F E σ) {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) {n m : ℕ}
    {JX : Matrix (Fin n) (Fin n) E} {JY : Matrix (Fin m) (Fin m) E}
    (co : Darboux (symp (R := AF F) (cA σ) (-1) (incM F JX) (incM F JY)) (Fin n × Fin m)) {χX χY : Chr F E}
    {om : UA σ JX × UA σ JY →* Module.End ℂ ((Fin n × Fin m → AF F) → ℂ)}
    (hW : IsUWeilPair (cA σ) (adeleClass F) ψ (-1) (incM F JX) (incM F JY) co χX χY om)
    {Φ : (Fin n × Fin m → AF F) → ℂ} (hΦ : Φ ∈ schA F (Fin n × Fin m)) :
    ∃ (C : ℝ) (k : ℕ), ∀ g h, ‖thetaSum F (om (g, h) Φ)‖ ≤ C * ((ht g : ℝ) * ht h) ^ k := by sorry
