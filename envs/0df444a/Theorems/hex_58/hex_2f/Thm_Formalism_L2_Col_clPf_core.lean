-- Prove2me | Theorems.hex_58.hex_2f.Thm_Formalism_L2_Col_clPf_core
-- name    : Formalism.L2.Col.clPf_core
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:27:42.481086+00:00
-- url     : https://prove2.me/theorems/582fee6a-2ae1-53af-9d8d-836afeacec4f
-- title:
--   Col: cl Pf core
-- statement:
--   The Col construction uses the cl Pf core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiA.lean#L426-L480
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiA.lean#L426-L480

import Definitions.hex_dc.hex_b5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhi
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiA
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
variable {k : Type} [CommRing k] {k₀ rS r t : ℕ}

theorem Formalism.L2.Col.clPf_core (hr : k₀ + rS < r) (ht : 0 < t) {A J : ℕ} (hA : A = r + J * t) {K : Type} [Field K] (ψ₀ : AddChar k K)
    (χ : ℕ → kˣ →* Kˣ) {G X C : ℕ → ℕ → k} (hG : clPfPat k₀ rS r t (A + t) (A + t) G) (hX : clPfPat k₀ rS r t (A + t) A X)
    (hC : clPfPat k₀ rS r t A A C) (hGu : IsUnit (clPfTop (A + t) G).det) :
    clPfPat k₀ rS r t (A + t) A (clPfMul A (clPfMul (A + t) G X) C) ∧
      clPfLam ψ₀ χ k₀ r t J (clPfMul A (clPfMul (A + t) G X) C) * (clPfUV (χ J) (clPfTop A (clPfMul A (clPfMul (A + t) G X) C)).det)⁻¹ =
        clPfLam ψ₀ χ k₀ r t (J + 1) G * (clPfUV (χ J) (clPfTop (A + t) G).det)⁻¹ *
          (clPfLam ψ₀ χ k₀ r t J C * (clPfUV (χ J) (clPfTop A C).det)⁻¹) *
            (clPfLam ψ₀ χ k₀ r t J X * (clPfUV (χ J) (clPfTop A X).det)⁻¹) := by sorry
