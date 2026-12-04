-- Prove2me | Theorems.hex_bc.hex_ee.Thm_Formalism_L2_Col_clPf_lamGvS
-- name    : Formalism.L2.Col.clPf_lamGvS
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:22:01.26025+00:00
-- url     : https://prove2.me/theorems/bceee30e-416f-524e-a691-109e7f477d13
-- title:
--   Col: cl Pf lam Gv S
-- statement:
--   The Col construction uses the cl Pf lam Gv S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiPf.lean#L234-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiPf.lean#L234-L248

import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiA
import Definitions.hex_5d.hex_8d.Def_Formalism_LocalToGlobal_Columns_OcbTIntOfStab
import Definitions.hex_b1.hex_ff.Def_Formalism_LocalToGlobal_Columns_FirstUnfoldingEqZeroOfNotIntegral
import Definitions.hex_e2.hex_ce.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem Formalism.L2.Col.clPf_lamGvS (ψ₀ : AddChar (𝓞 E ⧸ P.asIdeal) K) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) {k₀ r t J : ℕ} (hkr : k₀ < r)
    (M : ℕ → ℕ → E) (hM : ∀ p p', p < r + J * t → p' < r + J * t → IntAt P (M p p')) :
    LocE.lamGvS ψ₀ χ k₀ r t J M = clPfLam ψ₀ χ k₀ r t J (fun p p' => redP P (M p p')) := by sorry
