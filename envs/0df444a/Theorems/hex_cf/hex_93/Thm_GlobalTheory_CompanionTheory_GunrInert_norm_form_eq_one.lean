-- Prove2me | Theorems.hex_cf.hex_93.Thm_GlobalTheory_CompanionTheory_GunrInert_norm_form_eq_one
-- name    : GlobalTheory.CompanionTheory.GunrInert.norm_form_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:24:45.256135+00:00
-- url     : https://prove2.me/theorems/cf93e100-fd6f-5e4f-bb2a-f87f7907b036
-- title:
--   Gunr Inert: norm form eq one
-- statement:
--   The Gunr Inert construction uses the norm form eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedQuadraticConditionFive.lean#L58-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedQuadraticConditionFive.lean#L58-L105

import Mathlib
import Definitions.hex_b6.hex_90.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_QuadAtOf
import Definitions.hex_23.hex_8b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalEndomorphisms_HenselRoot
import Definitions.hex_e9.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolUTr
import Definitions.hex_1c.hex_76.Def_GroundTheory_GlobalFields_IdeleGroups_InfiniteProjInfiniteEmbeddingOfNe
import Definitions.hex_ab.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedQuadraticConditionFive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GunrInert
open PositivityTheory.PfSWUS.Loc
variable {K A : Type} [NormedField K] [IsUltrametricDist K] [CommRing A] [Algebra K A]

theorem GlobalTheory.CompanionTheory.GunrInert.norm_form_eq_one {D : K} (hD : ‖D‖ = 1) (hroot : ∀ u : K, ‖u - 1‖ < 1 → ∃ z : K, z ^ 2 = u)
    (hns : ¬ ∃ c : K, c * c = D) {X Y : K} (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) (hp : ¬ (‖X‖ < 1 ∧ ‖Y‖ < 1)) :
    ‖X * X - Y * Y * D‖ = 1 := by sorry
