-- Prove2me | Theorems.hex_6d.hex_04.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_latTup_update
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.latTup_update
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:29:47.10397+00:00
-- url     : https://prove2.me/theorems/6d043067-0a4e-44c1-b699-8e2a5051d075
-- title:
--   Pf: lat Tup update
-- statement:
--   The Pf construction uses the lat Tup update property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/RestrictedHeckeIntegralOfEdges.lean#L22-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/RestrictedHeckeIntegralOfEdges.lean#L22-L33

import Definitions.hex_bf.hex_eb.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_HeckeValueEstimateOfRecordValue
import Definitions.hex_cd.hex_90.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SmulUpdate
import Definitions.hex_a6.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RamifiedLatticeOfChainEstimates
import Definitions.hex_8e.hex_f4.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_GShiftRowGenMonomial
import Definitions.hex_d3.hex_79.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RestrictedHeckeIntegralOfEdges
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  (P : Places p O Kf)

theorem Formalism.MainNotions.FormalGroupSystem.Pf.latTup_update {L : P.Tup} (hL : P.IsLatTup L) {v : Fin P.nV}
    {A : Submodule (P.W v) (Fin (P.m + 1) → P.Qq v)} (hA : IsLattice (P.W v) A) :
    P.IsLatTup (Function.update L v A) := by sorry
