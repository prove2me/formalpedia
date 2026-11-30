-- Prove2me | Theorems.hex_5c.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_devissage_fcbba29e6e8f
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_devissage_fcbba29e6e8f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:17:19.403239+00:00
-- url     : https://prove2.me/theorems/5ce07ac5-f1f7-5f30-a05b-d520daec8a68
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman KHTheorem S devissage fcbba29e6e8f: P2 M Ground Theory Heights  Heights Kleiman KHTheorem S devissage fcbba29e6e8f
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman KHTheorem S devissage fcbba29e6e8f construction uses the P2 M Ground Theory Heights  Heights Kleiman KHTheorem S devissage fcbba29e6e8f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHTheoremSAux.lean#L152-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHTheoremSAux.lean#L152-L286

import Mathlib
import Definitions.hex_ac.hex_81.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgCechSt
import Definitions.hex_3a.hex_53.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgSFreeSt
import Definitions.hex_54.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgFiltSt
import Definitions.hex_a1.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CechHcSubsingletonOfBij
import Definitions.hex_a5.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGradedSubquot
import Definitions.hex_12.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenSESStep
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_fa.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHTheoremSAux
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.KHTheoremS
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_devissage_fcbba29e6e8f (hPF : KH.PrimeFiltStatement) (hS : IsNoetherianRing S)
    (C : ∀ (M : Type) [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M]
      [IsScalarTower S (MRingOver S ι) M], ((K → ℤ) → Submodule S M) → Prop)
    (h0 : C PUnit (fun _ => ⊥))
    (hext : ∀ (M' : Type) [AddCommGroup M'] [Module (MRingOver S ι) M'] [Module S M']
      [IsScalarTower S (MRingOver S ι) M'] (M : Type) [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M]
      [IsScalarTower S (MRingOver S ι) M] (M'' : Type) [AddCommGroup M''] [Module (MRingOver S ι) M'']
      [Module S M''] [IsScalarTower S (MRingOver S ι) M'']
      (𝓜' : (K → ℤ) → Submodule S M') (𝓜 : (K → ℤ) → Submodule S M) (𝓜'' : (K → ℤ) → Submodule S M'')
      (g : M' →ₗ[MRingOver S ι] M) (h : M →ₗ[MRingOver S ι] M''),
      KH.IsMGraded S ι 𝓜' → KH.IsMGraded S ι 𝓜 → KH.IsMGraded S ι 𝓜'' →
      KH.IsMGradedMap S ι 𝓜' 𝓜 g → KH.IsMGradedMap S ι 𝓜 𝓜'' h →
      Function.Injective g → Function.Surjective h → LinearMap.range g = LinearMap.ker h →
      C M' 𝓜' → C M'' 𝓜'' → C M 𝓜)
    (hq : ∀ 𝔭 : Ideal (MRingOver S ι), 𝔭.IsPrime → IsMultiHomogIdeal 𝔭 → ∀ e : K → ℤ,
      C (MRingOver S ι ⧸ 𝔭) (fun d => KH.quotPart S 𝔭 (d + e)))
    (M : Type) [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M] [IsScalarTower S (MRingOver S ι) M]
    (𝓜 : (K → ℤ) → Submodule S M) (hfin : Module.Finite (MRingOver S ι) M) (hgr : KH.IsMGraded S ι 𝓜) :
    C M 𝓜 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«KHTheoremS».«devissage» := P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_devissage_fcbba29e6e8f
