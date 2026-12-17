-- Prove2me | Theorems.hex_78.hex_e0.Thm_MainStatements_Tam_T2_tube_disj
-- name    : MainStatements.Tam.T2.tube_disj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:02:25.020674+00:00
-- url     : https://prove2.me/theorems/78e07213-4ec7-56a1-887d-1fefcfec866f
-- title:
--   T2: tube disj
-- statement:
--   The T2 construction uses the tube disj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/TubeMeasures/DisjointTubes/FrameCovolume/TubeDisj.lean#L21-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/TubeMeasures/DisjointTubes/FrameCovolume/TubeDisj.lean#L21-L167

import Definitions.hex_2d.hex_4f.Def_Development_WeilBound_RepresentationTheoryGL_TubeMeasures_DisjointTubes_TubeSt
import Definitions.hex_5d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivalenceGeneratedTorusRel
import Definitions.hex_f8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticGroupConjRationalPrincipalCongruence
import Definitions.hex_a5.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalCongruenceConjMemArithmeticGroup
import Definitions.hex_2f.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetEqOneUnitaryPrincipalCongruenceLevelThreeStatement
import Definitions.hex_2a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInvertibleUnitaryAdelicMatrixOfRationalUnitaryStatement
import Definitions.hex_1a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteFrameRealSpecialUnitary
import Definitions.hex_31.hex_9c.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_MuCardLeTwo
import Definitions.hex_a7.hex_69.Def_Development_WeilBound_RepresentationTheoryGL_TubeMeasures_DisjointTubes_FrameCovolume_TubeDisj
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_05.hex_76.Thm_Formalism_LFunctionChainParameters_ThickSetMeanBounds_SZ_rp
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_39.hex_42.Thm_PI_TermsAtPtFiniteW_LeviW_gram
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.CovTop.VolUp
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.StandardLattice Formalism.IndefR.Lev Formalism.IndefR.Datum GlobalTheory.AdelicScalar
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct
open MainStatements MainStatements.Tam MainStatements.Tam.T2
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

theorem MainStatements.Tam.T2.tube_disj (D : D7) (V : HSp D) (θ : InfFam D) (A : Frames V) (rp : GA D V →* (∀ ρ, Upq V ρ))
    (Ψ : Finset (D.host.E →+* ℂ)) (Gm : Matrix (Fin V.rank) (Fin V.rank) D.host.E) (σ : D.what₂.Tau ≃ Ψ)
    (π : (∀ ρ, Upq V ρ) → realSU Ψ Gm) (M : ℕ) (ι : Type) (X : ι → Data D.host.E V.rank) (g : ι → GA D V)
    (F : ι → Set (realSU Ψ Gm))
    (hM : 3 ≤ M) (hGm : Gm = -(V.gram)ᵀ) (hθ : IsInfFam θ) (hrp : IsRealPart V θ A rp)
    (hσ : ∀ ρ, (σ ρ).1 = tauE D ρ)
    (heq : ∀ (s' : realSU Ψ Gm) (b₀ : ∀ ρ, Upq V ρ), (∀ ρ, UpqT.mat (b₀ ρ) * A ρ =
      A ρ * ((s'.1 (σ ρ) : GL (Fin V.rank) ℂ) : Matrix (Fin V.rank) (Fin V.rank) ℂ)) → ∀ b, π (b₀ * b) = s' * π b)
    (hF : ∀ k, ∀ γ ∈ inReal Ψ Gm (X k).Γ, ∀ y ∈ F k, γ * y ∈ F k → γ = 1)
    (hdist : ∀ k k', UEquiv (IsCMField.complexConj D.host.E) (-(V.gram)ᵀ)
      (GlobalTheory.Member.latC V : Set (Fin V.rank → D.host.E)) M
      ((finHom V (g k)).1 : Matrix (Fin V.rank) (Fin V.rank) (RA (maximalRealSubfield D.host.E) D.host.E)) ((finHom V (g k')).1 : Matrix (Fin V.rank) (Fin V.rank) (RA (maximalRealSubfield D.host.E) D.host.E)) → k = k')
    (hXG : ∀ k, (X k).Gm = -(V.gram)ᵀ)
    (hXΛ : ∀ k, ((X k).Λ : Set (Fin V.rank → D.host.E)) = latOf (maximalRealSubfield D.host.E)
      ((finHom V (g k)).1 : Matrix (Fin V.rank) (Fin V.rank) (RA (maximalRealSubfield D.host.E) D.host.E)) (GlobalTheory.Member.latC V : Set (Fin V.rank → D.host.E)))
    (hXΓ : ∀ k γ, γ ∈ (X k).Γ ↔ IsUStab (X k).Gm (X k).Λ γ ∧ ∀ x ∈ (X k).Λ, ∃ y ∈ (X k).Λ,
      (γ : Matrix (Fin V.rank) (Fin V.rank) D.host.E) *ᵥ x - x = M • y) :
    ∀ δ ∈ GQ V, ∀ (k k' : ι) (y : GA D V), ((g k)⁻¹ * y ∈ KM V M ∧ π (rp y) ∈ F k) →
      ((g k')⁻¹ * (δ * y) ∈ KM V M ∧ π (rp (δ * y)) ∈ F k') → δ = 1 ∧ k = k' := by sorry
