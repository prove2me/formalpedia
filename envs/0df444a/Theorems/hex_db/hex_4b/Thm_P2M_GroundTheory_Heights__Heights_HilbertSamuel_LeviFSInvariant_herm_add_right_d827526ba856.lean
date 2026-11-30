-- Prove2me | Theorems.hex_db.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_herm_add_right_d827526ba856
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_herm_add_right_d827526ba856
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:54:05.651652+00:00
-- url     : https://prove2.me/theorems/db4b5db8-e75b-5b3b-9cdb-9914a1e08db1
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Levi FSInvariant herm add right d827526ba856: P2 M Ground Theory Heights  Heights Hilbert Samuel Levi FSInvariant herm add right d827526ba856
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Levi FSInvariant herm add right d827526ba856 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Levi FSInvariant herm add right d827526ba856 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLeviFSInvariant.lean#L134-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLeviFSInvariant.lean#L134-L135

import Mathlib
import Definitions.hex_08.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqLevi
import Definitions.hex_4e.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLeviFSInvariant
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
open ReciprocityTheory.ChartRestriction.G.Geo Filter Topology ComplexConjugate
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.LeviFSInvariant
variable {J : Type} [Fintype J]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_herm_add_right_d827526ba856 (a b b' : J → ℂ) : herm a (b + b') = herm a b + herm a b' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LeviFSInvariant».«herm_add_right» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_herm_add_right_d827526ba856
