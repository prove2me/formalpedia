-- Prove2me | Theorems.hex_7e.hex_43.Thm_Formalism_MainNotions_Gaps_LevGap_mem_dualSet_Lb
-- name    : Formalism.MainNotions.Gaps.LevGap.mem_dualSet_Lb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T07:41:09.47494+00:00
-- url     : https://prove2.me/theorems/7e436868-1bb4-5854-9a84-e2b0104e79bb
-- title:
--   Lev Gap: mem dual Set Lb
-- statement:
--   The Lev Gap construction uses the mem dual Set Lb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapLat.lean#L318-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapLat.lean#L318-L324

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LevGap
open NumberField Formalism.UG Formalism.BasicNotions
open Formalism.MainNotions.Gaps.LG
variable {E : Type} [Field E] [NumberField E]
variable {F : Type} [Field F] [NumberField F] [Algebra F E]

theorem Formalism.MainNotions.Gaps.LevGap.mem_dualSet_Lb {k : ℕ} (hk : 0 < k) (P : Par F E k) (hJ : P.J = 1) {y : Fin k → E} :
    y ∈ dualSet (P.σ : E →+* E) P.J P.Lb ↔
      P.σ (P.pz : E) * y ⟨0, hk⟩ ∈ (algebraMap (𝓞 E) E).range ∧
        ∀ i : Fin k, i ≠ ⟨0, hk⟩ → y i ∈ (algebraMap (𝓞 E) E).range := by sorry
