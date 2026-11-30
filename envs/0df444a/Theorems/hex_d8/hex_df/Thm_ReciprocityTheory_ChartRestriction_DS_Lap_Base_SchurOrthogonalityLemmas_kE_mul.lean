-- Prove2me | Theorems.hex_d8.hex_df.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_SchurOrthogonalityLemmas_kE_mul
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.Base.SchurOrthogonalityLemmas.kE_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T14:34:51.079152+00:00
-- url     : https://prove2.me/theorems/d8df5b82-dc3d-59fb-a91a-566d5a6eb917
-- title:
--   Schur Orthogonality Lemmas: k E mul
-- statement:
--   The Schur Orthogonality Lemmas construction uses the k E mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/KEConjTranspose.lean#L48-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/KEConjTranspose.lean#L48-L63

import Definitions.hex_57.hex_6b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_IsCompactUnitaryMat
import Definitions.hex_ce.hex_20.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_KEConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base ReciprocityTheory.ChartRestriction.DS.Lap.Base.SchurOrthogonalityLemmas
open Formalism.QuantumDeterminants
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.Base.SchurOrthogonalityLemmas.kE_mul (a b : Matrix (Fin k) (Fin k) ℂ) : kE k r (a * b) = kE k r a * kE k r b := by sorry
