-- Prove2me | Theorems.hex_5d.hex_d9.Thm_P2M_GlobalTheory_OrthSumLat_pair_iA__11293a9d51e0
-- name    : P2M_GlobalTheory_OrthSumLat_pair_iA__11293a9d51e0
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T00:45:56.708952+00:00
-- url     : https://prove2.me/theorems/5dd95171-03e3-5e48-957a-0cf5ad9db523
-- title:
--   P2 M Global Theory Orth Sum Lat pair i A  11293a9d51e0: P2 M Global Theory Orth Sum Lat pair i A  11293a9d51e0
-- statement:
--   The P2 M Global Theory Orth Sum Lat pair i A  11293a9d51e0 construction uses the P2 M Global Theory Orth Sum Lat pair i A  11293a9d51e0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsSelfDualOrthAt.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsSelfDualOrthAt.lean#L37-L41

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

theorem P2M_GlobalTheory_OrthSumLat_pair_iA__11293a9d51e0 {S A B : HSp D} (o : OrthDec S A B) (a : Fin A.rank → D.host.E) (y : Fin S.rank → D.host.E) :
    star (o.iA *ᵥ a) ⬝ᵥ S.gram *ᵥ y = star a ⬝ᵥ A.gram *ᵥ (o.qA *ᵥ y) := by sorry

alias «GlobalTheory».«OrthSumLat».«pair_iA'» := P2M_GlobalTheory_OrthSumLat_pair_iA__11293a9d51e0
