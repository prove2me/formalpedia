-- Prove2me | Theorems.hex_ab.hex_07.Thm_GlobalTheory_ExpandDenom_ev_rho_rho
-- name    : GlobalTheory.ExpandDenom.ev_rho_rho
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:03:12.849424+00:00
-- url     : https://prove2.me/theorems/ab07c3a7-ca0c-5e72-885c-adcc0a12ae1d
-- title:
--   Expand Denom: ev rho rho
-- statement:
--   The Expand Denom construction uses the ev rho rho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvalMapExistsScalarFactor.lean#L57-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvalMapExistsScalarFactor.lean#L57-L72

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ec.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFinitePureTensors
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_8f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformRationalTranslateQuasiInvariant
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_0a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneHermitianIdealCoprime
import Definitions.hex_f3.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerFixesScaledLatticeStatement
import Definitions.hex_c1.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceDualUniformDenominatorStatement
import Definitions.hex_06.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalMapExistsScalarFactor
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ExpandDenom
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ExpandDenom.ev_rho_rho {n d d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {W₁ : Spc F E d₁} (B : Base F E)
    (M : Model σ X W) (M₁ : Model σ X W₁) (H' : Plane E d d₁) (e₀ : Fn F n d →ₗ[ℂ] Fn F n d₁)
    (he : IsEv B M M₁ 1 H'.ι (iso0 n H') e₀) (hψ : IsStd B.ψ) (w u : Matrix (Fin n) (Fin d) (AE F E))
    (hu : u ∈ iso0 (F := F) n H') (Ψ : Fn F n d) (hΨ : Ψ ∈ schA F (Fin n × Fin d)) :
    e₀ (M.co.rho B.ψ w (M.co.rho B.ψ u Ψ)) =
      B.ψ (symp (R := AF F) (cA σ) (-1) (incM F X.J) (incM F W.J) w u) • e₀ (M.co.rho B.ψ w Ψ) := by sorry
