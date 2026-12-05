-- Prove2me | Theorems.hex_66.hex_82.Thm_GlobalTheory_CompanionTheory_EisJMir_isHt_of_top
-- name    : GlobalTheory.CompanionTheory.EisJMir.isHt_of_top
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T22:58:18.433803+00:00
-- url     : https://prove2.me/theorems/6682436e-2f6b-54ed-91aa-8a7b234d1956
-- title:
--   Eis JMir: is Ht of top
-- statement:
--   The Eis JMir construction uses the is Ht of top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsHtHalfSub.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsHtHalfSub.lean#L26-L28

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_04.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHtHalfSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open scoped NumberField.AdeleRing
open PositivityTheory.RgEis PositivityTheory.RgEis.So GroundTheory.Global
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisJMir
variable {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']

theorem GlobalTheory.CompanionTheory.EisJMir.isHt_of_top {Γ K P : Subgroup G} {η : G → ℝ} (h : IsHt Γ K ⊤ η) : IsHt Γ K P η := by sorry
