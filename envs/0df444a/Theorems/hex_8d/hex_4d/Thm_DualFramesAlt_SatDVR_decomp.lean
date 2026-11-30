-- Prove2me | Theorems.hex_8d.hex_4d.Thm_DualFramesAlt_SatDVR_decomp
-- name    : DualFramesAlt.SatDVR.decomp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:08:18.387917+00:00
-- url     : https://prove2.me/theorems/8d4d0d22-f0ef-45d9-91de-c1b4a2ff75c8
-- title:
--   Sat DVR: decomp
-- statement:
--   The Sat DVR construction uses the decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/SatDVR.lean#L149-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/SatDVR.lean#L149-L249

import Mathlib
import Definitions.hex_e1.hex_42.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_SatDVR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.SatDVR

theorem DualFramesAlt.SatDVR.decomp {O K : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field K] [Algebra O K] [IsFractionRing O K] {r m : ℕ} {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂]
    (C : ι₁ → Submodule K (Fin r → K)) (hC : ∀ τ, r ≤ Module.finrank K (C τ) + m)
    (F : ι₂ → Submodule K (Fin r → K)) (hF : ∀ τ, Module.finrank K (F τ) ≤ m) :
    ∃ L'' Lrest : Submodule O (Fin r → O), IsCompl L'' Lrest ∧
      Module.finrank O Lrest ≤ (Fintype.card ι₁ + Fintype.card ι₂) * m ∧
      (∀ τ, ∀ x ∈ L'', toK O K r x ∈ C τ) ∧
      (∀ τ, F τ ≤ Submodule.span K (toK O K r '' (Lrest : Set (Fin r → O)))) := by sorry
