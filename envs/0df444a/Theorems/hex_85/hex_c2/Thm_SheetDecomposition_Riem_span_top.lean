-- Prove2me | Theorems.hex_85.hex_c2.Thm_SheetDecomposition_Riem_span_top
-- name    : SheetDecomposition.Riem.span_top
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:15:21.615131+00:00
-- url     : https://prove2.me/theorems/85c26c9d-cf8e-5432-bc23-a5839d2afd28
-- title:
--   Riem: span top
-- statement:
--   The Riem construction uses the span top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/BaseUnifRiem.lean#L34-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/BaseUnifRiem.lean#L34-L53

import Definitions.hex_c4.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsEigenComponentPolynomial
import Definitions.hex_f9.hex_e6.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifRiem
import Theorems.hex_d6.hex_a4.Thm_LevelTowerAlt_span_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open scoped TensorProduct
noncomputable section
open SheetDecomposition SheetDecomposition.Riem
open GlobalTheory.CompanionTheory.Ar.Cusp.EigCoef
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]

theorem SheetDecomposition.Riem.span_top (R : RiemLat E g Λ) : Submodule.span ℝ (Set.range R.P) = ⊤ := by sorry
