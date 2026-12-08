-- Prove2me | Theorems.hex_c6.hex_4b.Thm_P2M_GlobalTheory_OrthSumLat_dsum_eq__44b173fb73b4
-- name    : P2M_GlobalTheory_OrthSumLat_dsum_eq__44b173fb73b4
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T00:45:28.687479+00:00
-- url     : https://prove2.me/theorems/c64b3380-4084-5820-8f42-7a862ff16a8a
-- title:
--   P2 M Global Theory Orth Sum Lat dsum eq  44b173fb73b4: P2 M Global Theory Orth Sum Lat dsum eq  44b173fb73b4
-- statement:
--   The P2 M Global Theory Orth Sum Lat dsum eq  44b173fb73b4 construction uses the P2 M Global Theory Orth Sum Lat dsum eq  44b173fb73b4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsSelfDualOrthAt.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsSelfDualOrthAt.lean#L33-L35

import Mathlib
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_95.hex_45.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CombAtSingleZero
import Definitions.hex_50.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSelfDualOrthAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.OrthSumLat
variable {D : D7}

theorem P2M_GlobalTheory_OrthSumLat_dsum_eq__44b173fb73b4 {S : HSp D} (x y : Fin S.rank → D.host.E) :
    ∑ i, ∑ j, star (x i) * S.gram i j * y j = star x ⬝ᵥ S.gram *ᵥ y := by sorry

alias «GlobalTheory».«OrthSumLat».«dsum_eq'» := P2M_GlobalTheory_OrthSumLat_dsum_eq__44b173fb73b4
