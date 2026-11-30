-- Prove2me | Theorems.hex_c8.hex_ae.Thm_PI_FoldDCUnfold_W_dc_core
-- name    : PI.FoldDCUnfold.W.dc_core
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T05:30:13.315245+00:00
-- url     : https://prove2.me/theorems/c8ae2d69-6390-511a-9825-5b9af0b156b9
-- title:
--   W: dc core
-- statement:
--   The W construction uses the dc core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FoldingUnfolding/DoubleCosetTranslation.lean#L10-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FoldingUnfolding/DoubleCosetTranslation.lean#L10-L44

import Mathlib
import Definitions.hex_d3.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FoldingUnfolding_TransExists
import Definitions.hex_07.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FoldingUnfolding_DoubleCosetTranslation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.SG.FoldBound Formalism.L2.SG.PoincareSeriesSquareIntegrable
open PI PI.FoldDCUnfold PI.FoldDCUnfold.W
universe u

theorem PI.FoldDCUnfold.W.dc_core {G : Type u} [Group G] (Γ S S' : Subgroup G) (hS : S ≤ Γ) (hS' : S' ≤ Γ)
    (R : Set G) (hR : IsDoubleTransversal Γ S S' R)
    (E : G → Set G) (hE : ∀ r ∈ R, IsRightTransversal S (stab S S' r) (E r))
    (p q : Σ r : R, E (r : G)) (s1 s2 : G) (hs1 : s1 ∈ S') (hs2 : s2 ∈ S')
    (heq : s1 * ((p.1 : G)⁻¹ * (p.2 : G)) = s2 * ((q.1 : G)⁻¹ * (q.2 : G))) :
    p = q ∧ s1 = s2 := by sorry
