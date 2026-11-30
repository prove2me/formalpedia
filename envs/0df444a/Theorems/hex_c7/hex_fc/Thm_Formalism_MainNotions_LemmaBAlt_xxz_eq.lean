-- Prove2me | Theorems.hex_c7.hex_fc.Thm_Formalism_MainNotions_LemmaBAlt_xxz_eq
-- name    : Formalism.MainNotions.LemmaBAlt.xxz_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:17:41.141371+00:00
-- url     : https://prove2.me/theorems/c7fc1610-105d-50b3-be60-95b047fa1580
-- title:
--   Lemma BAlt: xxz eq
-- statement:
--   The Lemma BAlt construction uses the xxz eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/JointTypeLatticeSaturated.lean#L252-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/JointTypeLatticeSaturated.lean#L252-L263

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_71.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_AntitoneOfAppend
import Definitions.hex_f9.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_JointTypeLatticeSaturated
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

theorem Formalism.MainNotions.LemmaBAlt.xxz_eq (D : Formalism.BasicNotions.D7) (O : Type) [CommRing O] {N r K : ℕ} [NeZero r] [NeZero K] (LL : Letters (Fin N))
    (B : Fin N → ℕ) (hK : N + r ≤ K) (PP : Set ((Fin (N + 1) → Fin r → ℤ) × (Fin (N + 1) → Fin K → ℤ)))
    (hPP : ∀ q ∈ PP, ∃ P : PPath (r + K) N LL B, P.mu = joinPT q.1 q.2) :
    XXZ O PP = Submodule.span O (pvec O r K LL B '' {x | (x.1.1.1, x.1.2.1) ∈ PP}) := by sorry
