-- Prove2me | Theorems.hex_77.hex_23.Thm_P2M_GlobalTheory_LocMod_RankZeroSrc_fromCols_toCols__be7eab9bea7c
-- name    : P2M_GlobalTheory_LocMod_RankZeroSrc_fromCols_toCols__be7eab9bea7c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T02:31:28.627875+00:00
-- url     : https://prove2.me/theorems/7723fb50-4c85-5cbb-862e-07832f8d0f87
-- title:
--   P2 M Global Theory Loc Mod Rank Zero Src from Cols to Cols  be7eab9bea7c: P2 M Global Theory Loc Mod Rank Zero Src from Cols to Cols  be7eab9bea7c
-- statement:
--   The P2 M Global Theory Loc Mod Rank Zero Src from Cols to Cols  be7eab9bea7c construction uses the P2 M Global Theory Loc Mod Rank Zero Src from Cols to Cols  be7eab9bea7c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitLocalPlaceUpWittExtendByZeroRankZero.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitLocalPlaceUpWittExtendByZeroRankZero.lean#L28-L32

import Mathlib
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_95.hex_45.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CombAtSingleZero
import Definitions.hex_90.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastDat
import Definitions.hex_4b.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntIndFromCols
import Definitions.hex_49.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_TypeChainPrincipalEntryNeZero
import Definitions.hex_f8.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumTransportSourceRationalIsometryStatement
import Definitions.hex_13.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_T2SpaceMatrixOfIsNonarchimedeanLocalField
import Definitions.hex_0b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitLocalPlaceUpWittExtendByZeroRankZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocMod GlobalTheory.LocMod.RankZeroSrc
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_LocMod_RankZeroSrc_fromCols_toCols__be7eab9bea7c {Z n : Type} (x : Matrix Z (n ⊕ Fin 0) k) : fromCols x.toCols₁ 0 = x := by sorry

alias «GlobalTheory».«LocMod».«RankZeroSrc».«fromCols_toCols₁» := P2M_GlobalTheory_LocMod_RankZeroSrc_fromCols_toCols__be7eab9bea7c
