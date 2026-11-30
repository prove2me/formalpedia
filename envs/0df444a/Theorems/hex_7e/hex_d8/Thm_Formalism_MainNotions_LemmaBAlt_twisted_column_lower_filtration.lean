-- Prove2me | Theorems.hex_7e.hex_d8.Thm_Formalism_MainNotions_LemmaBAlt_twisted_column_lower_filtration
-- name    : Formalism.MainNotions.LemmaBAlt.twisted_column_lower_filtration
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:20:37.718708+00:00
-- url     : https://prove2.me/theorems/7ed89880-72ef-57d3-91e1-534ededc060a
-- title:
--   Lemma BAlt: twisted column lower filtration
-- statement:
--   The Lemma BAlt construction uses the twisted column lower filtration property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L935-L969
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L935-L969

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

theorem Formalism.MainNotions.LemmaBAlt.twisted_column_lower_filtration [NeZero n] {B : Fin N → ℕ} (Pa : PPath n N LL B) (S : Set (Fin N)) (c : ℤ) (j0 : ℕ)
    (hj0 : j0 < N + 1) (hS : ∀ l : Fin N, l.val < j0 → l ∈ S) :
    ComponentsInFiltration (laurentDegreeFiltration N n 1) (columnBoundEntry (Pa.mu ⟨j0, hj0⟩ (lastIdx n)) c)
      (fun J => twistSub (R := ℤ) LL S (lastIdx n) (Kcol ℤ Pa.mu c j0 J)) := by sorry
