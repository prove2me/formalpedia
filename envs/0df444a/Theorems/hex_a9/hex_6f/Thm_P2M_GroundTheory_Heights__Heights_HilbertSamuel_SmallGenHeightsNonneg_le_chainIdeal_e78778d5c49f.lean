-- Prove2me | Theorems.hex_a9.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_le_chainIdeal_e78778d5c49f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_le_chainIdeal_e78778d5c49f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T16:15:34.173487+00:00
-- url     : https://prove2.me/theorems/a96fe91f-cb51-5ddc-a194-bca9c915a935
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Heights Nonneg le chain Ideal e78778d5c49f: P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Heights Nonneg le chain Ideal e787
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Heights Nonneg le chain Ideal e78778d5c49f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Heights Nonneg le chain Ideal e78778d5c49f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PSmallGenHeightsNonneg.lean#L115-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PSmallGenHeightsNonneg.lean#L115-L120

import Mathlib
import Definitions.hex_76.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StSmallGenHeightsNonneg
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_a6.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PSmallGenHeightsNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SmallGenHeightsNonneg
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_le_chainIdeal_e78778d5c49f {V : Ideal (MRing ι)} (hVm : IsMultiHomogIdeal V) (hh : IsHorizontal V) (j : ℕ) :
    V ≤ chainIdeal V j := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SmallGenHeightsNonneg».«le_chainIdeal» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_le_chainIdeal_e78778d5c49f
