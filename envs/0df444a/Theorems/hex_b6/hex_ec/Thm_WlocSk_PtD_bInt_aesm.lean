-- Prove2me | Theorems.hex_b6.hex_ec.Thm_WlocSk_PtD_bInt_aesm
-- name    : WlocSk.PtD.bInt_aesm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:29:04.527278+00:00
-- url     : https://prove2.me/theorems/b6ec5985-ccf3-4850-8eb3-d7f8f8526955
-- title:
--   Pt D: b Int aesm
-- statement:
--   The Pt D construction uses the b Int aesm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/AeProductMemUnipotentAndNilradical.lean#L67-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/AeProductMemUnipotentAndNilradical.lean#L67-L93

import Definitions.hex_69.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_PsiGenNorm
import Definitions.hex_33.hex_b7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_AeProductMemUnipotentAndNilradical
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology
open scoped InnerProductSpace ENNReal
open WlocSk WlocSk.PtD
open WlocSk Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.WuDecay Formalism.L2.SG.SplitPrimeNormLemmas
variable {k r : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Vp : Type} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp]
  {σ : Mat k r → (H →L[ℂ] H)} {π : Mat k r → (Vp →L[ℂ] Vp)}

theorem WlocSk.PtD.bInt_aesm (z : Fin (2 * r + k + 1) → ℂ) (c : Fin r → ℂ) (hσ : IsURepOn (Gr k r) σ)
    {μW μN : Measure (Mt k r)}
    (hUWc : IsClosed (UWset k r z)) (hUWG : UWset k r z ⊆ Gr k r)
    (hUWinv : ∀ h ∈ UWset k r z, h⁻¹ ∈ UWset k r z)
    (hπc : ∀ ξ : Vp, ContinuousOn (fun h => π h ξ) (UWset k r z))
    (hae : ∀ᵐ p ∂(μW.prod μN), Matrix.of p.1 ∈ UWset k r z ∧ Matrix.of p.1 * Matrix.of p.2 ∈ Gr k r)
    (w' : H) (ξ : Vp) (v : H) : AEStronglyMeasurable (bInt z c σ π w' ξ v) (μW.prod μN) := by sorry
