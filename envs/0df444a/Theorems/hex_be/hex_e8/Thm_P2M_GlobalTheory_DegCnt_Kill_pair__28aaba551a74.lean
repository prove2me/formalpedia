-- Prove2me | Theorems.hex_be.hex_e8.Thm_P2M_GlobalTheory_DegCnt_Kill_pair__28aaba551a74
-- name    : P2M_GlobalTheory_DegCnt_Kill_pair__28aaba551a74
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:08:58.359603+00:00
-- url     : https://prove2.me/theorems/bee8ef68-c7cb-5cda-912e-eff905375058
-- title:
--   P2 M Global Theory Deg Cnt Kill pair  28aaba551a74: P2 M Global Theory Deg Cnt Kill pair  28aaba551a74
-- statement:
--   The P2 M Global Theory Deg Cnt Kill pair  28aaba551a74 construction uses the P2 M Global Theory Deg Cnt Kill pair  28aaba551a74 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermFramePairIdealKillsDiscriminantModules.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermFramePairIdealKillsDiscriminantModules.lean#L50-L52

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_61.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfForall
import Definitions.hex_94.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFlagPairingCramerOfLeadingCoeffs
import Definitions.hex_ea.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairIdealKillsDiscriminantModules
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.Kill
open GlobalTheory.DegCnt.IdealPow GlobalTheory.DegCnt.BlockMinor GlobalTheory.DegCnt.FrameCramer GlobalTheory.DegCnt.Monomial GlobalTheory.UnimodQuot
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] {H : HermSpace K V} {r : ℕ}

theorem P2M_GlobalTheory_DegCnt_Kill_pair__28aaba551a74 (N : NF H r) (a b : Fin r) (ha : a.val < N.j) (hb : b.val < N.j) :
    H.B (N.F.e a.castSucc) (N.F'.e b.castSucc) =
      Formalism.MainNotions.S.Loc.ptEntryL N.w.blocks a b * ((N.sgn ⟨b, hb⟩ : ℤ) : K) := by sorry

alias «GlobalTheory».«DegCnt».«Kill».«pair'» := P2M_GlobalTheory_DegCnt_Kill_pair__28aaba551a74
