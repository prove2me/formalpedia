-- Prove2me | Theorems.hex_9c.hex_9c.Thm_Formalism_MainNotions_G_KAat_pt_smul
-- name    : Formalism.MainNotions.G.KAat.pt_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:57:04.381216+00:00
-- url     : https://prove2.me/theorems/9c9c9eb4-0721-5b11-ab58-9138b4c0a159
-- title:
--   KAat: pt smul
-- statement:
--   The KAat construction uses the pt smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartedClasses/OrbitOfPts.lean#L31-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartedClasses/OrbitOfPts.lean#L31-L46

import Definitions.hex_3d.hex_92.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_PStabEq
import Definitions.hex_e1.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_OrbitOfPts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.KAat
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Formalism.MainNotions.G.CmpJ.PStabEq
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {p : ℕ} {G : GAtP p}
variable {A : LocAt F E n G} {S : StepLevel F E σ J T f bad}
variable (H : LocGood σ J A) (hW : LocInt A) (hHc : LocHypC S A) (hA : A.ActB)
  (hΓ : ∀ i (γ : (G.lev i).Γ), (A.yG i)⁻¹ * bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) (A.gamI i γ) * A.yG i ∈
        UPts σ J (FiniteAdeleRing (𝓞 F) F) ∧
      ∀ w : HeightOneSpectrum (𝓞 F), ((p : ℕ) : 𝓞 F) ∉ w.asIdeal → bc (prV (E := E) w)
        ((A.yG i)⁻¹ * bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) (A.gamI i γ) * A.yG i) ∈ S.Uloc w)
include H hA hΓ

theorem Formalism.MainNotions.G.KAat.pt_smul (i : G.comp) (g : ∀ v, GL (Fin (G.P.m + 1)) (G.P.Qq v)) (y : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F))
    (γ₀ : GL (Fin n) E) (κ₀ : S.U)
    (hx : A.IsPt i g (bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ₀ * y * κ₀.1)) (γ : (G.lev i).Γ) :
    ∃ κ₁ : S.U, A.IsPt i (fun v => (G.lev i).act v γ * g v)
      (bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) (A.gamI i γ * γ₀) * y * κ₁.1) := by sorry
