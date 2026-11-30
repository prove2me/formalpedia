-- Prove2me | Theorems.hex_a9.hex_65.Thm_GlobalTheory_LoopC_DetCard_idxN_dualInH
-- name    : GlobalTheory.LoopC.DetCard.idxN_dualInH
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:40:17.054118+00:00
-- url     : https://prove2.me/theorems/a965c939-56a7-51e3-9b81-a89df3398507
-- title:
--   Det Card: idx N dual In H
-- statement:
--   The Det Card construction uses the idx N dual In H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DefiniteLatticeDiscriminantModuleCardDetSq.lean#L59-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DefiniteLatticeDiscriminantModuleCardDetSq.lean#L59-L63

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLatticeLatIn
import Definitions.hex_9e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteLatticeDiscriminantModuleCardDetSq
import Theorems.hex_89.hex_ac.Thm_GlobalTheory_Mass_DetAgree_idxN_dualInH

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.DetCard
open NumberField GlobalTheory.Mass Formalism.HermitianLatticesTheory Formalism.MainNotions.S
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module (𝓞 K) V] [Module K V]
  [IsScalarTower (𝓞 K) K V]
variable [StarRing K]

theorem GlobalTheory.LoopC.DetCard.idxN_dualInH (h : V →ₗ⋆[K] V →ₗ[K] K) {U : Submodule K V} {N : Submodule (𝓞 K) V}
    (hU : Submodule.span K (N : Set V) = U) :
    idxN (Lat.dualInH h N) N = discN (hRes h U) (latIn U N) := by sorry
