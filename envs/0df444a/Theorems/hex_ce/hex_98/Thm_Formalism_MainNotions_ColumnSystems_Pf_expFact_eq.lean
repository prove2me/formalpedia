-- Prove2me | Theorems.hex_ce.hex_98.Thm_Formalism_MainNotions_ColumnSystems_Pf_expFact_eq
-- name    : Formalism.MainNotions.ColumnSystems.Pf.expFact_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:06:09.936128+00:00
-- url     : https://prove2.me/theorems/ce980fcd-928d-59d9-adf1-4e64fb1482cc
-- title:
--   Pf: exp Fact eq
-- statement:
--   The Pf construction uses the exp Fact eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/Kummer.lean#L61-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/Kummer.lean#L61-L63

import Definitions.hex_5d.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_RestBlockForm
import Definitions.hex_44.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Kummer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial

theorem Formalism.MainNotions.ColumnSystems.Pf.expFact_eq {ι : Type*} [Fintype ι] {n : ℕ} (μ : ι × Fin n →₀ ℕ) :
    expFact μ = ∏ x : ι, ∏ c : Fin n, (μ (x, c)).factorial := by sorry
