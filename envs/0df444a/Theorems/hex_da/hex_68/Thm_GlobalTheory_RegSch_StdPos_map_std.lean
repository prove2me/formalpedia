-- Prove2me | Theorems.hex_da.hex_68.Thm_GlobalTheory_RegSch_StdPos_map_std
-- name    : GlobalTheory.RegSch.StdPos.map_std
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:15:04.021035+00:00
-- url     : https://prove2.me/theorems/da68bbb0-514c-54d1-b6e6-e81afea8fddc
-- title:
--   Std Pos: map std
-- statement:
--   The Std Pos construction uses the map std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsGoodCompatThree.lean#L108-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsGoodCompatThree.lean#L108-L114

import Mathlib
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SphericalEisensteinSeriesOnGroup
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Definitions.hex_b9.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsGoodCompatThree
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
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
noncomputable section
open scoped Matrix NNReal TensorProduct Classical
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.RegSW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RegSch GlobalTheory.RegSch.StdPos
open Formalism.UG (cT bc cT_mul cT_one)
open Matrix
variable {R : Type} [CommRing R] (s : R →+* R) {n r m : ℕ} (J : Matrix (Fin n) (Fin n) R)

theorem GlobalTheory.RegSch.StdPos.map_std {A : Type} [CommRing A] {s' : A →+* A} {φ : A →+* R} (h : ∀ x, φ (s' x) = s (φ x)) (c : GL (Fin m) A)
    (P P' : Matrix (Fin r) (Fin n) A) (Q : Matrix (Fin m) (Fin n) A) :
    (cT s' P * P + cT s' Q * ((cT s' (c⁻¹).1 * (c⁻¹).1) * Q) + cT s' P' * P').map φ =
      cT s (P.map φ) * P.map φ + cT s (Q.map φ) * ((cT s ((bc φ c)⁻¹).1 * ((bc φ c)⁻¹).1) * Q.map φ) +
        cT s (P'.map φ) * P'.map φ := by sorry
