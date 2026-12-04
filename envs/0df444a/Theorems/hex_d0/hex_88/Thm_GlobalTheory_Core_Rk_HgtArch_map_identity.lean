-- Prove2me | Theorems.hex_d0.hex_88.Thm_GlobalTheory_Core_Rk_HgtArch_map_identity
-- name    : GlobalTheory.Core.Rk.HgtArch.map_identity
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:32:49.862694+00:00
-- url     : https://prove2.me/theorems/d0881321-9a5a-5b5f-81b2-e470a7ba7a4c
-- title:
--   Hgt Arch: map identity
-- statement:
--   The Hgt Arch construction uses the map identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoublingHeightAtRealPlaceLeOne.lean#L65-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoublingHeightAtRealPlaceLeOne.lean#L65-L75

import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_93.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingHeightAtRealPlaceLeOne
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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

theorem GlobalTheory.Core.Rk.HgtArch.map_identity (φ : A →+* ℂ) (hφ : ∀ x, φ (ρ x) = star (φ x)) (Z α binv : Matrix m m A)
    (h : Formalism.UG.cT ρ (Z * α) * (Formalism.UG.cT ρ binv * binv) * (Z * α) + Formalism.UG.cT ρ α * (Formalism.UG.cT ρ binv * binv) * α =
      Formalism.UG.cT ρ binv * binv + Formalism.UG.cT ρ binv * binv) :
    (Z.map φ * α.map φ)ᴴ * ((binv.map φ)ᴴ * binv.map φ) * (Z.map φ * α.map φ) +
      (α.map φ)ᴴ * ((binv.map φ)ᴴ * binv.map φ) * α.map φ =
      (binv.map φ)ᴴ * binv.map φ + (binv.map φ)ᴴ * binv.map φ := by sorry
