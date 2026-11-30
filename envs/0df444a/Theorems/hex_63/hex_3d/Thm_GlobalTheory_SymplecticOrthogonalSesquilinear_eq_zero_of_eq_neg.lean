-- Prove2me | Theorems.hex_63.hex_3d.Thm_GlobalTheory_SymplecticOrthogonalSesquilinear_eq_zero_of_eq_neg
-- name    : GlobalTheory.SymplecticOrthogonalSesquilinear.eq_zero_of_eq_neg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:16:17.400533+00:00
-- url     : https://prove2.me/theorems/633dc373-5eef-5276-b9be-a64587b3173c
-- title:
--   Symplectic Orthogonal Sesquilinear: eq zero of eq neg
-- statement:
--   The Symplectic Orthogonal Sesquilinear construction uses the eq zero of eq neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/SymplecticAdelicFormBiadditiveAlternatingRationa.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/SymplecticAdelicFormBiadditiveAlternatingRationa.lean#L17-L20

import Mathlib
import Definitions.hex_08.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OmAtSmulRight
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasDerivAtZeroAndIsTheta
import Definitions.hex_e0.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SymplecticAdelicFormBiadditiveAlternatingRationa
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare GlobalTheory.VacUnique
open GlobalTheory GlobalTheory.SymplecticOrthogonalSesquilinear

theorem GlobalTheory.SymplecticOrthogonalSesquilinear.eq_zero_of_eq_neg {F R : Type} [Field F] [CharZero F] [CommRing R] [Algebra F R] {a : R} (h : a = -a) :
    a = 0 := by sorry
