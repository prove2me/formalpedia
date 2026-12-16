-- Prove2me | Theorems.hex_c7.hex_ba.Thm_Formalism_MainNotions_G_CmpJ_PStabEq_card_eq
-- name    : Formalism.MainNotions.G.CmpJ.PStabEq.card_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:41:01.679488+00:00
-- url     : https://prove2.me/theorems/c7baee90-2014-569b-a8ca-8cb64e249404
-- title:
--   PStab Eq: card eq
-- statement:
--   The PStab Eq construction uses the card eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/PStabEq.lean#L227-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/PStabEq.lean#L227-L243

import Definitions.hex_f6.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_KerLabelsMu
import Definitions.hex_d1.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_StepIn
import Definitions.hex_1c.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_LocCore
import Definitions.hex_7b.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ColSpanMap
import Definitions.hex_cd.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NatActRVtupR
import Definitions.hex_e9.hex_90.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsOrb
import Definitions.hex_3d.hex_92.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_PStabEq
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_b2.hex_f0.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_smul
import Theorems.hex_e6.hex_14.Thm_Formalism_LT_LTL_stab
import Theorems.hex_13.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_smul
import Theorems.hex_e2.hex_19.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_smul
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PStabEq
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {p : ℕ} {G : GAtP p}
variable {A : LocAt F E n G} (S : StepLevel F E σ J T f bad)
variable {S}
variable (H : LocGood σ J A) (hW : LocInt A) (hH : LocHyp S A) (hHc : LocHypC S A) (hbad : ∀ w ∈ bad, ((p : ℕ) : 𝓞 F) ∉ w.asIdeal)
  (hA : A.ActB)
  (hΓ : ∀ i (γ : (G.lev i).Γ), (A.yG i)⁻¹ * bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) (A.gamI i γ) * A.yG i ∈
        UPts σ J (FiniteAdeleRing (𝓞 F) F) ∧
      ∀ w : HeightOneSpectrum (𝓞 F), ((p : ℕ) : 𝓞 F) ∉ w.asIdeal → bc (prV (E := E) w)
        ((A.yG i)⁻¹ * bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) (A.gamI i γ) * A.yG i) ∈ S.Uloc w)
  (hU : ∀ i (γ : (G.lev i).Γ), A.gamI i γ ∈ UJ (σ : E →+* E) J)
include H hW hH hHc hbad hA hΓ hU

theorem Formalism.MainNotions.G.CmpJ.PStabEq.card_eq (i : G.comp) (hinj : Function.Injective (A.gamI i)) (hon : GamOnto S A i) (L : G.P.Tup)
    (g : ∀ v, GL (Fin (G.P.m + 1)) (G.P.Qq v))
    (hL : ∀ v, L v = colSpan (G.P.W v) (g v : Matrix (Fin (G.P.m + 1)) (Fin (G.P.m + 1)) (G.P.Qq v)))
    {cl : Type} {stab : cl → Type} [∀ c, Group (stab c)] (y : cl → UPts σ J (FiniteAdeleRing (𝓞 F) F))
    (stabI : ∀ c, stab c →* UJ (σ : E →+* E) J) (hsinj : ∀ c, Function.Injective (stabI c))
    (hrange : ∀ c (γ : UJ (σ : E →+* E) J), γ ∈ (stabI c).range ↔
      bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ.1 ∈ S.U.map (MulAut.conj (y c).1).toMonoidHom)
    (c : cl) (γ₀ : GL (Fin n) E) (hγ₀ : γ₀ ∈ UJ (σ : E →+* E) J) (κ₀ : S.U)
    (hx : A.IsPt i g (bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ₀ * (y c).1 * κ₀.1)) :
    Nat.card (stab c) = Nat.card {γ : (G.lev i).Γ // (G.lev i).smul γ L = L} := by sorry
