-- Prove2me | Theorems.hex_9e.hex_52.Thm_GlobalTheory_KerRat_kerOf_move
-- name    : GlobalTheory.KerRat.kerOf_move
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:16:21.497495+00:00
-- url     : https://prove2.me/theorems/9e520816-0cf5-53f4-8c68-fca536767b57
-- title:
--   Ker Rat: ker Of move
-- statement:
--   The Ker Rat construction uses the ker Of move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RatTermOfRatStep.lean#L32-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RatTermOfRatStep.lean#L32-L77

import Mathlib
import Definitions.hex_3b.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BelowFiniteNonempty
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_d1.hex_da.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SubstitutionAdjoint
import Definitions.hex_6e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HomConjEquivMemHomAt
import Definitions.hex_13.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RatTermOfRatStep
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.KerT
noncomputable section
open GlobalTheory GlobalTheory.KerRat
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K]

theorem GlobalTheory.KerRat.kerOf_move {a b : ℕ} {SB : Finset (HeightOneSpectrum (𝓞 E))} {V V' : Type} [AddCommGroup V] [Module K V]
    [AddCommGroup V'] [Module K V'] (th : ThDist E K a b SB V V') (Sa : Finset (HeightOneSpectrum (𝓞 E))) (cA cB : ℕ)
    (rho : UF E a →* Module.End K V) (rho' : UF E b →* Module.End K V') (γ : UF E a) (γ' : UF E b)
    (N : Submodule (𝓞 E) (Sp E a)) (fr fr₂ : Frs E a SB) (N' : Submodule (𝓞 E) (Sp E b)) (fr' fr₂' : Frs E b SB)
    (Ξ Ξ₂ : HomE E a b → K)
    (hcong : ∀ x x', x - x' ∈ mulLat cB (homAt Sa N N') → th N fr N' fr' cB x = th N fr N' fr' cB x')
    (heq : ∀ x, th (gmap γ.1 N) fr₂ (gmap γ'.1 N') fr₂' cB (γ'.1.toLinearMap ∘ₗ x ∘ₗ γ.1.symm.toLinearMap) =
      (rho' γ') ∘ₗ (th N fr N' fr' cB x) ∘ₗ (rho γ⁻¹))
    (hΞ : ∀ x z, z ∈ mulLat cB (homAt Sa N N') → Ξ (x + z) = Ξ x)
    (hΞ₂ : ∀ x : HomE E a b, Ξ₂ (γ'.1.toLinearMap ∘ₗ x ∘ₗ γ.1.symm.toLinearMap) = Ξ x) :
    kerOf th Sa cA cB (gmap γ.1 N) fr₂ (gmap γ'.1 N') fr₂' Ξ₂ =
      (rho' γ') ∘ₗ kerOf th Sa cA cB N fr N' fr' Ξ ∘ₗ (rho γ⁻¹) := by sorry
