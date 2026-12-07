-- Prove2me | Theorems.hex_96.hex_f0.Thm_PositivityTheory_ThKW_GenR_rat_ind
-- name    : PositivityTheory.ThKW.GenR.rat_ind
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:01:52.356217+00:00
-- url     : https://prove2.me/theorems/96f07170-26f8-50c0-815f-4d3bb72ea71e
-- title:
--   Gen R: rat ind
-- statement:
--   The Gen R construction uses the rat ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/AutGen.lean#L80-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/AutGen.lean#L80-L112

import Definitions.hex_bc.hex_88.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutDef
import Definitions.hex_6a.hex_04.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutGenA
import Definitions.hex_5a.hex_8c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InfiniteNormOne
import Definitions.hex_5c.hex_a3.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutGen
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Topology Kronecker ComplexOrder Classical
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil GlobalTheory.FinLatF GlobalTheory.RealWeilF GlobalTheory.WeilPartsF
open PositivityTheory PositivityTheory.ThKW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {B : Base F E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E}
  {ξ₀ : E} {θ : InfinitePlace F → (Ainf F ⊗[F] E →+* ℂ)} {ι : (InfinitePlace F → ℂ) →+ AEF F E}
  {Λ : Submodule (𝓞 E) (Matrix (Fin nT) (Fin nS) E)} {hc : HeisClosedF σ JS JT ξ₀ B.ψ} {w : 𝓞 E} {lam : ℕ →* ℂ}
  {Om : GAF σ JS × GAF σ JT →* Module.End ℂ (thetaSubF σ JS JT ξ₀ B.ψ)}
  {s : Matrix (IxF F nS nT) (IxF F nS nT) ℂ}
open PositivityTheory.ThKW.GenR

theorem PositivityTheory.ThKW.GenR.rat_ind (c : E ≃ₐ[F] E) (hcm : IsCMExt F E (c : E →ₐ[F] E)) {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
    (hJ : IsHermND (c : E →ₐ[F] E) J) (R : GAF (c : E →ₐ[F] E) J → Prop) (h1 : R 1)
    (hm : ∀ g ∈ GQF (c : E →ₐ[F] E) J, ∀ g' ∈ GQF (c : E →ₐ[F] E) J, R g → R g' → R (g * g'))
    (hr : ∀ g x u, GlobalTheory.UnRep.hermE c Jᵀ x x ≠ 0 → IsRatF (c : E →ₐ[F] E) J g (GlobalTheory.UnRep.refl c Jᵀ x u) → R g) :
    ∀ g ∈ GQF (c : E →ₐ[F] E) J, R g := by sorry
