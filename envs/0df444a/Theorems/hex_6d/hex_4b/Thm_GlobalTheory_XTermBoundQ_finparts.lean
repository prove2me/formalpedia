-- Prove2me | Theorems.hex_6d.hex_4b.Thm_GlobalTheory_XTermBoundQ_finparts
-- name    : GlobalTheory.XTermBoundQ.finparts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:44:15.55449+00:00
-- url     : https://prove2.me/theorems/6d4b2bc5-e932-5268-9edb-6b23a41e1f27
-- title:
--   XTerm Bound Q: finparts
-- statement:
--   The XTerm Bound Q construction uses the finparts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawIdentityConfigBThird.lean#L61-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawIdentityConfigBThird.lean#L61-L89

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationLeviIntegralImports
import Definitions.hex_35.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaReal
import Definitions.hex_09.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaFinite
import Definitions.hex_2c.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaGlobal
import Definitions.hex_96.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SobolevBoundFiniteFamily
import Definitions.hex_2d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawIdentityConfigBThird
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.XTermBoundQ
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.XTermBoundQ.finparts {B : Base F E} {a a' n₁ d₁ : ℕ} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W}
    {om' : Rep σ G.V' G.W} (hT : IsTriple B G X om om') {X₁ : Spc F E n₁} {W₁ : Spc F E d₁} {M₂ : Model σ X₁ W₁}
    {V₂ : Spc F E a} {H₀ : Plane E a n₁} {j₀ j₁ : ℕ} (hH₀ : H₀.IsAdapted σ B (reS G.V V₂) X₁ j₀ j₁)
    (H' : Plane E (a + a') d₁) {e : Fn F a (a + a') →ₗ[ℂ] Fn F n₁ d₁}
    (he : IsEv B G.M M₂ H₀.ι H'.ι (isoA H₀ H') e) {K : Subgroup (UA σ G.V.J)} (hK : IsStab B K)
    {Φ : Fn F a (a + a')} (hΦ : Φ ∈ PolData B G.M) (h : UA σ G.W.J) :
    ∃ (m : ℕ) (c : Fin m → Fin n₁ × Fin d₁ → Af F) (φ : Fin m → (Fin n₁ × Fin d₁ → Af F) → ℂ),
      (∀ j, φ j ∈ SB _) ∧ ∀ k ∈ K, ∀ (l : (AE F E)ˣ) (x : Fin n₁ × Fin d₁ → AF F),
        e (G.M.co.rho B.ψ (shiftA H₀ H' l) (om (k, h) Φ)) x =
          ∑ j, e (G.M.co.rho B.ψ (shiftA H₀ H' l) (om (k, h) Φ)) (fun q => ((x q).1, c j q)) * φ j (fun q => (x q).2) := by sorry
