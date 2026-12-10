-- Prove2me | Theorems.hex_71.hex_4f.Thm_Formalism_L2_Ker_TE_jetMap_pullD
-- name    : Formalism.L2.Ker.TE.jetMap_pullD
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T04:50:07.415712+00:00
-- url     : https://prove2.me/theorems/714fe670-4e07-5f87-87b9-832c00f54d04
-- title:
--   TE: jet Map pull D
-- statement:
--   The TE construction uses the jet Map pull D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThetaLocalEquivalence/ThEquivPAmbOfTiesD.lean#L26-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThetaLocalEquivalence/ThEquivPAmbOfTiesD.lean#L26-L52

import Mathlib
import Definitions.hex_53.hex_d9.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ThEquivPAmbOfTies
import Definitions.hex_c2.hex_33.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RatKDeg
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_4e.hex_97.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ThEquivPAmbOfTiesD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions
open Formalism.L2.Ker.TE
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {a b : ℕ}

theorem Formalism.L2.Ker.TE.jetMap_pullD (σ : K →+* ℂ) (cD : ι → ℂ) (G : VCx ι a b → ℂ) (hG : ContDiff ℂ ⊤ G)
    (g : ι → Matrix (Fin a) (Fin a) K) (h : ι → Matrix (Fin b) (Fin b) K) (L : VCx ι a b →ₗ[ℂ] VCx ι a b)
    (hL : ∀ k : DVar ι a b, L (coordX k) =
      ∑ p : Fin b × Fin a, (σ (h k.1 p.1 k.2.1) * σ (g k.1 k.2.2 p.2)) • coordX ((k.1, p.1, p.2) : DVar ι a b))
    (lam : ι → DomWeight a) (n : ι → ℕ)
    (J J' : (DVar ι a b →₀ ℕ) → K) (κ κ' : ℂ) (hJ : ∀ m, (∀ τ, degAt m τ = opDeg lam n τ) → σ (J m) = κ * jetC cD G m)
    (hJ' : ∀ m, (∀ τ, degAt m τ = opDeg lam n τ) → σ (J' m) = κ' * jetC cD (fun z => G (L z)) m) (r : K) (hr : κ' = σ r * κ)
    (P : Pol K ι a) (hP : P ∈ DIV.VV K lam) (hgP : Formalism.GradedWeylDivisibility.blockAct K g P ∈ DIV.VV K lam) :
    jetMap J' n P = (r * ∏ τ, (g τ).det ^ n τ) • Formalism.GradedWeylDivisibility.blockAct K h (jetMap J n (Formalism.GradedWeylDivisibility.blockAct K g P)) := by sorry
