-- Prove2me | Theorems.hex_4c.hex_11.Thm_Formalism_FourierDecayAlt_P_S3x6_card_unit_norm_vectors
-- name    : Formalism.FourierDecayAlt.P.S3x6.card_unit_norm_vectors
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T20:47:48.322594+00:00
-- url     : https://prove2.me/theorems/4c116a8c-015e-433c-bc73-61f8b6e28fde
-- title:
--   S3x6: card unit norm vectors
-- statement:
--   The S3x6 construction uses the card unit norm vectors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RestrictOrthogonalComplementNondeg.lean#L149-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RestrictOrthogonalComplementNondeg.lean#L149-L157

import Definitions.hex_df.hex_73.Def_Formalism_HermitianCurvature_MemParahoricTimesPrincipalCongruenceIff
import Definitions.hex_43.hex_79.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictOrthogonalComplementNondeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.S3x6
open Module
variable {K : Type} [Field K] {σ : K →+* K}

theorem Formalism.FourierDecayAlt.P.S3x6.card_unit_norm_vectors (hσ : Inv σ) [Finite K] (s : ℕ → ℕ)
    (hs : ∀ n, Nat.card {w : Fin n → K // ∑ i, σ (w i) * w i = 1} = s n) (n : ℕ)
    (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V] (h : V →ₛₗ[σ] V →ₗ[K] K)
    (hh : Herm h) (hn : Nondeg h) (hfin : finrank K V = n) :
    Nat.card {v : V // h v v = 1} = s n := by sorry
