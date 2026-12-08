-- Prove2me | Theorems.hex_5f.hex_cf.Thm_Formalism_L2_Col_unfTh_kerOfD
-- name    : Formalism.L2.Col.unfTh_kerOfD
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T00:52:22.656337+00:00
-- url     : https://prove2.me/theorems/5fcf4870-b761-5d91-a63d-fb9d76be3d79
-- title:
--   Col: unf Th ker Of D
-- statement:
--   The Col construction uses the unf Th ker Of D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThHypDeg.lean#L96-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThHypDeg.lean#L96-L110

import Mathlib
import Definitions.hex_c2.hex_33.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RatKDeg
import Definitions.hex_f1.hex_a1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivConcrete
import Definitions.hex_08.hex_6a.Def_Formalism_LocalToGlobal_Columns_RecChainUnfOne
import Definitions.hex_21.hex_a5.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThHypDeg
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker MvPolynomial Matrix Module
variable {X : Fields} {a b : ℕ}

theorem Formalism.L2.Col.unfTh_kerOfD (Am : Amb X) (σ₀ : X.K →+* ℂ) (hσ : Am.σ₀ = σ₀) (Sall SB : Finset (HeightOneSpectrum (𝓞 X.E))) (cA cB : ℕ) (hA : 0 < cA) (hB : 0 < cB)
    (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (mU : HeightOneSpectrum (𝓞 X.E) → X.Kˣ) (mI : SB → X.E → X.K)
    (lam : X.Tau → DomWeight a) (lam' : X.Tau → DomWeight b) (n : X.Tau → ℕ) (s' s : X.Tau → ℤ)
    (hn : ∀ τ, s' τ + (lam τ).detShift = (n τ : ℤ)) (hs : ∀ τ, (lam' τ).detShift = -s τ) (hV : JetInVV X.K lam lam' n)
    (hsm : Am.ESmooth a b) (hrat : Am.JetsRatDeg a b Sall (cA * cB) (opDeg lam n))
    (N : Submodule (𝓞 X.E) (Sp X.E a)) (fr : Frs X.E a SB) (N' : Submodule (𝓞 X.E) (Sp X.E b)) (fr' : Frs X.E b SB) (hN : IsSdLat N) (hN' : IsSdLat N')
    (Ξ : HomE X.E a b → X.K) (P : VV X.K lam) :
    evV X.emb 1 lam' σ₀ (kerOf (thDistC Am Sall SB (cA * cB) sel mU mI lam lam' n) Sall cA cB N fr N' fr' Ξ P) =
      (σ₀ (muInvDet sel SB mU mI N fr * (muInvDet sel SB mU mI N' fr')⁻¹) * (Am.chiF a b N N')⁻¹) •
        mulFun (fun y' => (dePow σ₀ b s y')⁻¹)
          (unfTh σ₀ Am.cD (Am.thDat Sall cA cB N N' Ξ) (mulFun (dePow σ₀ a s') (evV X.emb 1 lam σ₀ P))) := by sorry
