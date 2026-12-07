-- Prove2me | Theorems.hex_48.hex_f3.Thm_GlobalTheory_LeviTorusH_dot_yx
-- name    : GlobalTheory.LeviTorusH.dot_yx
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T22:52:45.044069+00:00
-- url     : https://prove2.me/theorems/48f3bf64-1756-5607-a36f-c8c9d8721f53
-- title:
--   Levi Torus H: dot yx
-- statement:
--   The Levi Torus H construction uses the dot yx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianAdaptedPlaneRestriction.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianAdaptedPlaneRestriction.lean#L46-L48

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

theorem GlobalTheory.LeviTorusH.dot_yx : Y ⬝ᵥ J *ᵥ (fun i => c (X i)) = 1 := by sorry
