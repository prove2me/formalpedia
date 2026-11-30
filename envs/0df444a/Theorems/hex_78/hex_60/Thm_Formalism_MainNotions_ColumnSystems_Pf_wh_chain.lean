-- Prove2me | Theorems.hex_78.hex_60.Thm_Formalism_MainNotions_ColumnSystems_Pf_wh_chain
-- name    : Formalism.MainNotions.ColumnSystems.Pf.wh_chain
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:48:33.652517+00:00
-- url     : https://prove2.me/theorems/78605294-6cd3-5667-9c52-fe401b98d3ba
-- title:
--   Pf: wh chain
-- statement:
--   The Pf construction uses the wh chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/DegSplit.lean#L22-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/DegSplit.lean#L22-L48

import Definitions.hex_33.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_FTDefs
import Definitions.hex_83.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentChainDegreeEven
import Definitions.hex_81.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_DegSplit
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

theorem Formalism.MainNotions.ColumnSystems.Pf.wh_chain {K : Type} [CommRing K] {N r t : ℕ} (ω : BVar N r t → ℕ) (ωL : Fin (N + 1) → ℕ)
    (h1 : ∀ a c, ω (Sum.inl (a, c)) = ωL a) (deg : Fin N → ℕ) (y : MvPolynomial (Fin N × Fin r) K)
    (hy : y ∈ Pol K r deg) :
    IsWeightedHomogeneous ω (rename (chainEmb N r t) y) (∑ a, deg a * ωL (Fin.castSucc a)) := by sorry
