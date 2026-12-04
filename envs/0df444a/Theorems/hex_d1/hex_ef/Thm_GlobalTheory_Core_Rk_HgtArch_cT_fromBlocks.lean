-- Prove2me | Theorems.hex_d1.hex_ef.Thm_GlobalTheory_Core_Rk_HgtArch_cT_fromBlocks
-- name    : GlobalTheory.Core.Rk.HgtArch.cT_fromBlocks
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:32:03.54833+00:00
-- url     : https://prove2.me/theorems/d1efbbfa-d40c-54bc-a913-905d127fc373
-- title:
--   Hgt Arch: c T from Blocks
-- statement:
--   The Hgt Arch construction uses the c T from Blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoublingHeightAtRealPlaceLeOne.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoublingHeightAtRealPlaceLeOne.lean#L20-L22

import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_93.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingHeightAtRealPlaceLeOne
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
open scoped ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.HgtArch
open Matrix
variable {A : Type} [CommRing A] (ρ : A →+* A) {m : Type} [Fintype m] [DecidableEq m]

theorem GlobalTheory.Core.Rk.HgtArch.cT_fromBlocks (P Q R S : Matrix m m A) :
    Formalism.UG.cT ρ (fromBlocks P Q R S) = fromBlocks (Formalism.UG.cT ρ P) (Formalism.UG.cT ρ R) (Formalism.UG.cT ρ Q) (Formalism.UG.cT ρ S) := by sorry
