-- Prove2me | Theorems.hex_8f.hex_c7.Thm_Formalism_L2_Col_ctl_lamJsym_lamJ
-- name    : Formalism.L2.Col.ctl_lamJsym_lamJ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T06:43:41.819405+00:00
-- url     : https://prove2.me/theorems/8fc7ea5f-7edb-5c39-b603-01051cbfafbf
-- title:
--   Col: ctl lam Jsym lam J
-- statement:
--   The Col construction uses the ctl lam Jsym lam J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTopLawB.lean#L44-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTopLawB.lean#L44-L53

import Definitions.hex_77.hex_01.Def_Formalism_LocalToGlobal_Columns_ChainTopLaw
import Definitions.hex_b6.hex_9f.Def_Formalism_LocalToGlobal_Columns_ReferenceKernelEquivOfLastComponent
import Definitions.hex_b1.hex_66.Def_Formalism_LocalToGlobal_Columns_ChainTopLawB
import Theorems.hex_2c.hex_d8.Thm_Formalism_L2_Col_SameAt_refl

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

theorem Formalism.L2.Col.ctl_lamJsym_lamJ {K : Type} [Field K] (σ₀ : K →+* ℂ) (ψ₀ : AddChar (𝓞 E ⧸ P.asIdeal) K)
    (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) {n k₀ rS t j : ℕ} (ht : 0 < t) (hn : k₀ + 2 * rS + 1 + j * t ≤ n) (h : k₀ + 2 * rS + 1 ≤ n)
    (M : ↥(HJsym (𝓞 E ⧸ P.asIdeal) n k₀ (k₀ + 2 * rS + 1) t j rS h)) :
    letI := resField P
    σ₀ ((lamJsym ψ₀ χ n k₀ (k₀ + 2 * rS + 1) t j rS h M : Kˣ) : K) =
      Formalism.L2.Forms.lamJ (glmPsi (RingEquiv.refl (𝓞 E ⧸ P.asIdeal)) σ₀ ψ₀) (fun s => glmChi (RingEquiv.refl (𝓞 E ⧸ P.asIdeal)) σ₀ (χ s))
        (k₀ + 2 * rS + 1) t j k₀ ((M.1 : Matrix (Fin n) (Fin n) (𝓞 E ⧸ P.asIdeal)).map (RingEquiv.refl (𝓞 E ⧸ P.asIdeal))) := by sorry
