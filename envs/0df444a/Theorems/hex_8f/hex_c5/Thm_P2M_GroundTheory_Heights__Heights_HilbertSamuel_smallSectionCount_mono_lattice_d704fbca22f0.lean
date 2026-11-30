-- Prove2me | Theorems.hex_8f.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_smallSectionCount_mono_lattice_d704fbca22f0
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_smallSectionCount_mono_lattice_d704fbca22f0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:28:09.831655+00:00
-- url     : https://prove2.me/theorems/8fc5cfb7-3df3-5281-bc2c-b0db2bd4fdcf
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel small Section Count mono lattice d704fbca22f0: P2 M Ground Theory Heights  Heights Hilbert Samuel small Section Count mono lattice d704fbca22f0
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel small Section Count mono lattice d704fbca22f0 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel small Section Count mono lattice d704fbca22f0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SmallSectionCountMonoLattice.lean#L19-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SmallSectionCountMonoLattice.lean#L19-L32

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_e1.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmallSectionCountMonoLattice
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
open ReciprocityTheory.ChartRestriction.G.Geo Filter
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_smallSectionCount_mono_lattice_d704fbca22f0 {Ω : Type*} [CommRing Ω] (P : ℕ → Ω → Prop) {La La' : ℕ → AddSubgroup Ω}
    (τ : ℕ) (hle : La τ ≤ La' τ) (hfin : {s : La' τ | P τ (s : Ω)}.Finite) :
    smallSectionCount P La τ ≤ smallSectionCount P La' τ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«smallSectionCount_mono_lattice» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_smallSectionCount_mono_lattice_d704fbca22f0
