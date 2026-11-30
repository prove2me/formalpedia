-- Prove2me | Theorems.hex_75.hex_67.Thm_Formalism_MainNotions_LemmaBAlt_filtration_bound_later_columns
-- name    : Formalism.MainNotions.LemmaBAlt.filtration_bound_later_columns
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:14:53.753141+00:00
-- url     : https://prove2.me/theorems/756752ee-23b7-5cc0-8972-b9d56d2736ed
-- title:
--   Lemma BAlt: filtration bound later columns
-- statement:
--   The Lemma BAlt construction uses the filtration bound later columns property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L1011-L1027
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L1011-L1027

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
open Formalism.MainNotions.G.GLWeightTheory
variable {N n : ℕ} (LL : Letters (Fin N))

theorem Formalism.MainNotions.LemmaBAlt.filtration_bound_later_columns (e : ℤ) (S : Set (Fin N)) (jj : Fin n) (mu : Fin (N + 1) → Fin n → ℤ) (c s : ℤ) (j0 : ℕ)
    (hout : ∀ l : Fin N, j0 ≤ l.val → l ∉ S)
    (h0 : ComponentsInFiltration (laurentDegreeFiltration N n e) s (fun J => twistSub (R := ℤ) LL S jj (Kcol ℤ mu c j0 J))) (j : ℕ) (hj : j0 ≤ j) :
    ComponentsInFiltration (laurentDegreeFiltration N n e) s (fun J => twistSub (R := ℤ) LL S jj (Kcol ℤ mu c j J)) := by sorry
