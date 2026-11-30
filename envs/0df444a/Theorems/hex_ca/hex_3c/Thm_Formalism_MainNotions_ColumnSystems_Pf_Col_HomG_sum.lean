-- Prove2me | Theorems.hex_ca.hex_3c.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_HomG_sum
-- name    : Formalism.MainNotions.ColumnSystems.Pf.Col.HomG.sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:58:15.493147+00:00
-- url     : https://prove2.me/theorems/ca3cec33-8357-4d1e-a1b4-005dc7a30691
-- title:
--   Hom G: sum
-- statement:
--   The Hom G construction uses the sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/KGShift.lean#L29-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/KGShift.lean#L29-L36

import Definitions.hex_5b.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_CanonicalTranslateJetIdentity
import Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit
import Mathlib
import Definitions.hex_22.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_KGShift
import Theorems.hex_d1.hex_5a.Thm_Formalism_MainNotions_LemmaBAlt_B2_Ord_sum
import Theorems.hex_62.hex_3d.Thm_Formalism_MainNotions_LemmaBAlt_HomD_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.LemmaBAlt.B2
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.Col
variable {σ R : Type} [CommRing R]

theorem Formalism.MainNotions.ColumnSystems.Pf.Col.HomG.sum {φ : (σ →₀ ℕ) →+ ℕ} {d : ℕ} {ι : Type} (s : Finset ι) (P : ι → MvPolynomial σ R)
    (h : ∀ i ∈ s, HomG φ d (P i)) : HomG φ d (∑ i ∈ s, P i) := by sorry
