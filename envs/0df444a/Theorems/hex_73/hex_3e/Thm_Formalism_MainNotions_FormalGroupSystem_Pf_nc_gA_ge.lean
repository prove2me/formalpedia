-- Prove2me | Theorems.hex_73.hex_3e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nc_gA_ge
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.nc_gA_ge
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:24:39.542286+00:00
-- url     : https://prove2.me/theorems/733e10a4-8107-569c-aaa2-bb9e5ac4f98c
-- title:
--   Pf: nc g A ge
-- statement:
--   The Pf construction uses the nc g A ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NcSummableMin.lean#L147-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NcSummableMin.lean#L147-L166

import Definitions.hex_09.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RelativePresentationOfD7
import Definitions.hex_d3.hex_d7.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NcSummableMin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Finset
variable {n' k1 : ℕ}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.nc_gA_ge (p t : ℕ) (TT : Finset (Fin n')) (lam0 : Fin n' → Fin (k1 + 1) → ℤ) (w : ℕ → Fin n' → ℤ) (j : ℕ)
    (hp : 2 ≤ p) (ya zc : Fin n' → ℝ) (dlv : ℝ) (ex : Fin n' → ℕ → Prop) [∀ s, DecidablePred (ex s)]
    (h1 : ∀ s ∈ TT, ya s ≤ al TT lam0 s) (h0 : ∀ s, 0 ≤ al TT lam0 s)
    (h2 : ∀ s, (cap t TT lam0 w j s : ℝ) ≤ zc s) (h3 : ∀ s, 0 ≤ cap t TT lam0 w j s)
    (hex : ∀ s ∈ TT, ∀ e, 2 * e + 1 ∈ dSet TT s → ex s e)
    (hd : de p t TT lam0 w j ≤ dlv) :
    ∑ s ∈ TT, ∑' e : ℕ, (if ex s e then 0 else
        max 0 (ya s / ((p : ℝ)) ^ (2 * e + 1) - zc (Formalism.MainNotions.G.posAdd s (2 * e + 1)))) - dlv ≤
      gA p t TT lam0 w j := by sorry
