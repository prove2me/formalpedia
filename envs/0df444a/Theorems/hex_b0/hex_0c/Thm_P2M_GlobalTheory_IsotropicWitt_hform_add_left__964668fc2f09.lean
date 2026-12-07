-- Prove2me | Theorems.hex_b0.hex_0c.Thm_P2M_GlobalTheory_IsotropicWitt_hform_add_left__964668fc2f09
-- name    : P2M_GlobalTheory_IsotropicWitt_hform_add_left__964668fc2f09
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:26:11.939211+00:00
-- url     : https://prove2.me/theorems/b00c5c07-bea6-5918-add5-f735577436d0
-- title:
--   P2 M Global Theory Isotropic Witt hform add left  964668fc2f09: P2 M Global Theory Isotropic Witt hform add left  964668fc2f09
-- statement:
--   The P2 M Global Theory Isotropic Witt hform add left  964668fc2f09 construction uses the P2 M Global Theory Isotropic Witt hform add left  964668fc2f09 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicVectorRationalOrbit.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicVectorRationalOrbit.lean#L34-L35

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_45.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsReflection
import Definitions.hex_84.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicVectorRationalOrbit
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
open GlobalTheory GlobalTheory.IsotropicWitt
open Formalism.UG GlobalTheory.WittTransitivity
variable {A : Type} [Field A] [CharZero A] (c : A →+* A) {M : ℕ} (K : Matrix (Fin M) (Fin M) A)

theorem P2M_GlobalTheory_IsotropicWitt_hform_add_left__964668fc2f09 (x y z : Fin M → A) : hform c K (x + y) z = hform c K x z + hform c K y z := by sorry

alias «GlobalTheory».«IsotropicWitt».«hform_add_left'» := P2M_GlobalTheory_IsotropicWitt_hform_add_left__964668fc2f09
