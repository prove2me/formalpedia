-- Prove2me | Theorems.hex_50.hex_08.Thm_Formalism_L2_Col_ctl_top
-- name    : Formalism.L2.Col.ctl_top
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T06:44:09.264148+00:00
-- url     : https://prove2.me/theorems/5008ddb5-d92b-5e4d-8f75-fdc820dfab27
-- title:
--   Col: ctl top
-- statement:
--   The Col construction uses the ctl top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTopLawB.lean#L61-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTopLawB.lean#L61-L169

import Definitions.hex_77.hex_01.Def_Formalism_LocalToGlobal_Columns_ChainTopLaw
import Definitions.hex_b6.hex_9f.Def_Formalism_LocalToGlobal_Columns_ReferenceKernelEquivOfLastComponent
import Definitions.hex_b1.hex_66.Def_Formalism_LocalToGlobal_Columns_ChainTopLawB
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem Formalism.L2.Col.ctl_top (hlaw : CtlPhiLaw) (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hu : ((q : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) {K : Type} [Field K]
    (σ₀ : K →+* ℂ) (ψ₀ : AddChar (𝓞 E ⧸ P.asIdeal) K) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) {k₀ rS r t m n' N c' : ℕ}
    (hc' : c' = 0) (hr0 : r = k₀ + 2 * rS + 1) (hm : 2 ≤ m) (ht : 0 < t) (hn' : n' = r + (m - 1) * t) (hN : N = r + m * t + 1)
    (hrn' : r ≤ n') (hrN : r ≤ N)
    {κ : Sp E n' ≃ₗ[E] Sp E n'} (hκ : κ ∈ GLint E n' P) {H : GL (Fin n') (𝓞 E ⧸ P.asIdeal)}
    (hH : H ∈ HJsym (𝓞 E ⧸ P.asIdeal) n' k₀ r t (m - 1) rS hrn')
    (hred : ∀ x ∈ stdAt E n' P, redV P (κ x) = (H⁻¹).1.mulVec (redV P x))
    {κ' : Sp E N ≃ₗ[E] Sp E N} (hκ' : κ' ∈ GLint E N P) {H' : GL (Fin N) (𝓞 E ⧸ P.asIdeal)}
    (hH' : H' ∈ HXmsym (𝓞 E ⧸ P.asIdeal) N k₀ r t m rS hrN)
    (hred' : ∀ x ∈ stdAt E N P, redV P (κ' x) = (H'⁻¹).1.mulVec (redV P x))
    (y : HomE E n' N) (hy : ∀ j l, IntAt P (y (Pi.single j 1) l)) :
    LocE.unitV (χ (m - 1)) (LinearEquiv.det κ : E) * LocE.unitV (χ (m - 1))⁻¹ (LinearEquiv.det κ' : E) *
        LocE.PhiGS (P := P) q ψ₀ χ k₀ rS r t m c' n' 0 (N - 1)
          (prXpG E N ∘ₗ (κ'.symm.toLinearMap ∘ₗ y ∘ₗ κ.toLinearMap) ∘ₗ LinearMap.funLeft E E (Fin.castAdd c')) =
      ((lamXmsym ψ₀ χ N k₀ r t m rS hrN ⟨H', hH'⟩ : Kˣ) : K) * ((lamJsym ψ₀ χ n' k₀ r t (m - 1) rS hrn' ⟨H, hH⟩ : Kˣ) : K)⁻¹ *
        LocE.PhiGS (P := P) q ψ₀ χ k₀ rS r t m c' n' 0 (N - 1) (prXpG E N ∘ₗ y ∘ₗ LinearMap.funLeft E E (Fin.castAdd c')) := by sorry
