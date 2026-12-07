-- Prove2me | Theorems.hex_d1.hex_d2.Thm_GlobalTheory_LeviTorusH_torus_mulVec_y
-- name    : GlobalTheory.LeviTorusH.torus_mulVec_y
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T22:42:43.880063+00:00
-- url     : https://prove2.me/theorems/d1d23719-51a2-5d7f-b4e3-4a8a772aab09
-- title:
--   Levi Torus H: torus mul Vec y
-- statement:
--   The Levi Torus H construction uses the torus mul Vec y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianAdaptedPlaneRestriction.lean#L57-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianAdaptedPlaneRestriction.lean#L57-L62

import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPlaneRestriction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviTorusH
open Matrix
variable {R : Type} [CommRing R] {n m : ℕ}
variable {c : R →+* R} {J : Matrix (Fin n) (Fin n) R} {X Y : Fin n → R}
  (hc : ∀ r, c (c r) = r) (hJ : ∀ i j, c (J j i) = J i j)
  (hXY : X ⬝ᵥ J *ᵥ (fun i => c (Y i)) = 1)
include hc hJ hXY

theorem GlobalTheory.LeviTorusH.torus_mulVec_y (t : Rˣ) (hYY : Y ⬝ᵥ J *ᵥ (fun i => c (Y i)) = 0) :
    torusMat c J X Y t *ᵥ Y = c (↑t⁻¹ : R) • Y := by sorry
