-- Prove2me | Theorems.hex_53.hex_f8.Thm_P2M_GlobalTheory_IwaPlace_DualIso_pair_sub__e9b6e71c0b6d
-- name    : P2M_GlobalTheory_IwaPlace_DualIso_pair_sub__e9b6e71c0b6d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T21:18:50.529082+00:00
-- url     : https://prove2.me/theorems/53f85f4c-34cf-5a00-b28d-002f6a07bdff
-- title:
--   P2 M Global Theory Iwa Place Dual Iso pair sub  e9b6e71c0b6d: P2 M Global Theory Iwa Place Dual Iso pair sub  e9b6e71c0b6d
-- statement:
--   The P2 M Global Theory Iwa Place Dual Iso pair sub  e9b6e71c0b6d construction uses the P2 M Global Theory Iwa Place Dual Iso pair sub  e9b6e71c0b6d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsIsotropicDualColumnsSelfDualLatticeAtPlace.lean#L72-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsIsotropicDualColumnsSelfDualLatticeAtPlace.lean#L72-L75

import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_71.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIsotropicDualColumnsSelfDualLatticeAtPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.IwaPlace Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.IwaPlace GlobalTheory.IwaPlace.DualIso
variable {D : D7}

theorem P2M_GlobalTheory_IwaPlace_DualIso_pair_sub__e9b6e71c0b6d (S : HSp D) {ρ : ℕ} {ε : AE D} (c c' : Mx D S.rank ρ) (K : Mx D ρ ρ)
    (hcc' : adj c ⬝ (gA S ⬝ c') = ε • (1 : Mx D ρ ρ)) :
    adj (c' - c ⬝ K) ⬝ (gA S ⬝ c') = adj c' ⬝ (gA S ⬝ c') - adj K ⬝ (ε • (1 : Mx D ρ ρ)) := by sorry

alias «GlobalTheory».«IwaPlace».«DualIso».«pair_sub'» := P2M_GlobalTheory_IwaPlace_DualIso_pair_sub__e9b6e71c0b6d
