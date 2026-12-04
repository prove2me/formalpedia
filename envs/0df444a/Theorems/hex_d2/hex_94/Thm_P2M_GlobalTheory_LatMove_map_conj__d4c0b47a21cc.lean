-- Prove2me | Theorems.hex_d2.hex_94.Thm_P2M_GlobalTheory_LatMove_map_conj__d4c0b47a21cc
-- name    : P2M_GlobalTheory_LatMove_map_conj__d4c0b47a21cc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:41:38.922863+00:00
-- url     : https://prove2.me/theorems/d2942077-7004-5907-80c9-47100c5c89f7
-- title:
--   P2 M Global Theory Lat Move map conj  d4c0b47a21cc: P2 M Global Theory Lat Move map conj  d4c0b47a21cc
-- statement:
--   The P2 M Global Theory Lat Move map conj  d4c0b47a21cc construction uses the P2 M Global Theory Lat Move map conj  d4c0b47a21cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoubledCompactSubgroupConjHermitianSpace.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoubledCompactSubgroupConjHermitianSpace.lean#L37-L39

import Mathlib
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
import Definitions.hex_82.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledCompactSubgroupConjHermitianSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP
open GlobalTheory GlobalTheory.LatMove

theorem P2M_GlobalTheory_LatMove_map_conj__d4c0b47a21cc {G H : Type} [Group G] [Group H] (f : G →* H) (g x : G) :
    f (g⁻¹ * x * g) = (f g)⁻¹ * f x * f g := by sorry

alias «GlobalTheory».«LatMove».«map_conj'» := P2M_GlobalTheory_LatMove_map_conj__d4c0b47a21cc
