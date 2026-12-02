-- Prove2me | Theorems.hex_a8.hex_04.Thm_Formalism_MainNotions_G_GramWindowAlt_bnd_foldr
-- name    : Formalism.MainNotions.G.GramWindowAlt.bnd_foldr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T12:25:55.259603+00:00
-- url     : https://prove2.me/theorems/a8046b42-874c-5745-96c5-be20960fa8e9
-- title:
--   Gram Window Alt: bnd foldr
-- statement:
--   The Gram Window Alt construction uses the bnd foldr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow/NormFockLe.lean#L69-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow/NormFockLe.lean#L69-L80

import Definitions.hex_2f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_LvlDef
import Definitions.hex_f5.hex_91.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_GramWindow2Proved
import Definitions.hex_46.hex_1d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_FinPosEqCast
import Definitions.hex_de.hex_c1.Def_Formalism_MahlerMeasure_FinalM
import Definitions.hex_a0.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_NormFockLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GramWindowAlt
open MvPolynomial Finset Formalism.GM Formalism.GM.M.PhiIntegrality
variable {p : ℕ} [hp : Fact p.Prime] {σ : Type} {r : ℕ}

theorem Formalism.MainNotions.G.GramWindowAlt.bnd_foldr {ι : Type} (φ : ι → MvPolynomial σ ℚ_[p] →ₗ[ℚ_[p]] MvPolynomial σ ℚ_[p]) (c : ℕ) (l : List ι)
    (h : ∀ i ∈ l, ∀ k u, Bnd ((p : ℝ) ^ k) u → Bnd ((p : ℝ) ^ (k + c)) (φ i u)) (k : ℕ) (u : MvPolynomial σ ℚ_[p])
    (hu : Bnd ((p : ℝ) ^ k) u) :
    Bnd ((p : ℝ) ^ (k + l.length * c)) ((l.foldr (fun i acc => φ i ∘ₗ acc) LinearMap.id) u) := by sorry
