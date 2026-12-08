-- Prove2me | Theorems.hex_8f.hex_40.Thm_Formalism_L2_Col_ctl_lamGBS_lamJ
-- name    : Formalism.L2.Col.ctl_lamGBS_lamJ
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T05:45:56.782575+00:00
-- url     : https://prove2.me/theorems/8f40e0aa-a00d-5a5f-96cd-89a85b912269
-- title:
--   Col: ctl lam GBS lam J
-- statement:
--   The Col construction uses the ctl lam GBS lam J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTopLaw.lean#L542-L610
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTopLaw.lean#L542-L610

import Definitions.hex_51.hex_75.Def_Formalism_LocalToGlobal_Columns_LastRowColLevSym
import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_c9.hex_43.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_SymLevEnt
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF
import Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
import Definitions.hex_77.hex_01.Def_Formalism_LocalToGlobal_Columns_ChainTopLaw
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

theorem Formalism.L2.Col.ctl_lamGBS_lamJ {K k' : Type} [Field K] [Field k'] (e : (𝓞 E ⧸ P.asIdeal) ≃+* k') (σ₀ : K →+* ℂ)
    (ψ₀ : AddChar (𝓞 E ⧸ P.asIdeal) K) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) {k₀ r t j n : ℕ} (hkr : k₀ < r) (hrn : r + j * t ≤ n)
    {κ : Sp E n ≃ₗ[E] Sp E n} (hκ : κ ∈ GLint E n P) {H : Matrix (Fin n) (Fin n) (𝓞 E ⧸ P.asIdeal)}
    (hred : ∀ x ∈ stdAt E n P, redV P (κ x) = H.mulVec (redV P x)) :
    σ₀ (LocE.lamGBS q ψ₀ χ k₀ r t j n 0 κ.toLinearMap) =
      Formalism.L2.Forms.lamJ (glmPsi e σ₀ ψ₀) (fun s => glmChi e σ₀ (χ s)) r t j k₀ (H.map e) := by sorry
