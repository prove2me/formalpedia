-- Prove2me | Theorems.hex_7b.hex_e9.Thm_P2M_GlobalTheory_IwaDecomp_intAt_sum__a2f842645547
-- name    : P2M_GlobalTheory_IwaDecomp_intAt_sum__a2f842645547
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T21:14:21.233887+00:00
-- url     : https://prove2.me/theorems/7be99281-7fd4-51bf-b701-4766f48f9696
-- title:
--   P2 M Global Theory Iwa Decomp int At sum  a2f842645547: P2 M Global Theory Iwa Decomp int At sum  a2f842645547
-- statement:
--   The P2 M Global Theory Iwa Decomp int At sum  a2f842645547 construction uses the P2 M Global Theory Iwa Decomp int At sum  a2f842645547 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SelfDualLatticeAtPlaceSplitsHyperbolicPlusCore.lean#L25-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SelfDualLatticeAtPlaceSplitsHyperbolicPlusCore.lean#L25-L32

import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_c4.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeAtPlaceSplitsHyperbolicPlusCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.IwaPlace Matrix
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IwaDecomp
variable {D : D7}

theorem P2M_GlobalTheory_IwaDecomp_intAt_sum__a2f842645547 {v : Pl D} {ι : Type} (s : Finset ι) (f : ι → AE D) (h : ∀ i ∈ s, f i ∈ intAt D (· = v)) :
    ∑ i ∈ s, f i ∈ intAt D (· = v) := by sorry

alias «GlobalTheory».«IwaDecomp».«intAt_sum'» := P2M_GlobalTheory_IwaDecomp_intAt_sum__a2f842645547
