-- Prove2me | Theorems.hex_d4.hex_98.Thm_GlobalTheory_Core_Rk_HgtArch_diag_identity
-- name    : GlobalTheory.Core.Rk.HgtArch.diag_identity
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:32:41.95995+00:00
-- url     : https://prove2.me/theorems/d498a463-285e-52a5-af8c-4eddbfa6eb2c
-- title:
--   Hgt Arch: diag identity
-- statement:
--   The Hgt Arch construction uses the diag identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoublingHeightAtRealPlaceLeOne.lean#L27-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoublingHeightAtRealPlaceLeOne.lean#L27-L63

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

theorem GlobalTheory.Core.Rk.HgtArch.diag_identity (Z b binv : Matrix m m A) (P : Matrix (m ⊕ m) (m ⊕ m) A) (hbb : b * binv = 1)
    (hKD : P.toBlocks₂₁ + P.toBlocks₂₂ = P.toBlocks₁₁ + P.toBlocks₁₂)
    (hU : Formalism.UG.cT ρ (fromBlocks binv 0 0 binv * (fromBlocks Z 0 0 1 * P) * fromBlocks b 0 0 b) *
      (fromBlocks binv 0 0 binv * (fromBlocks Z 0 0 1 * P) * fromBlocks b 0 0 b) = 1) :
    Formalism.UG.cT ρ (Z * (P.toBlocks₁₁ + P.toBlocks₁₂)) * (Formalism.UG.cT ρ binv * binv) * (Z * (P.toBlocks₁₁ + P.toBlocks₁₂)) +
      Formalism.UG.cT ρ (P.toBlocks₁₁ + P.toBlocks₁₂) * (Formalism.UG.cT ρ binv * binv) * (P.toBlocks₁₁ + P.toBlocks₁₂) =
      Formalism.UG.cT ρ binv * binv + Formalism.UG.cT ρ binv * binv := by sorry
