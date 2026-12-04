-- Prove2me | Theorems.hex_b4.hex_37.Thm_GlobalTheory_BCT_ClsFin_cocycle_finite_comm
-- name    : GlobalTheory.BCT.ClsFin.cocycle_finite_comm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:19:26.532811+00:00
-- url     : https://prove2.me/theorems/b43764d9-8dd6-5cce-8190-e141ee96f2cc
-- title:
--   Cls Fin: cocycle finite comm
-- statement:
--   The Cls Fin construction uses the cocycle finite comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteTwistedClassesCharpoly.lean#L15-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteTwistedClassesCharpoly.lean#L15-L39

import Mathlib
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_2b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAevalEqOfSeparable
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_85.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitsModSqFiniteOfFields
import Definitions.hex_ce.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteSqEqOneOfFiniteAlgebra
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_0c.hex_c8.Def_GroundTheory_LocalFields_FiniteExtension
import Definitions.hex_82.hex_f9.Def_GroundTheory_LocalFields_UnitsPowers
import Definitions.hex_25.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTwistedClassesCharpoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical TensorProduct
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.ClsFin

theorem GlobalTheory.BCT.ClsFin.cocycle_finite_comm {A : Type} [CommGroup A] (hsq : ∃ F : Set A, F.Finite ∧ ∀ t, ∃ f ∈ F, ∃ s, t = f * s ^ 2)
    (h2 : {t : A | t ^ 2 = 1}.Finite) (τ : A →* A) :
    ∃ F : Set A, F.Finite ∧ ∀ t, t * τ t = 1 → ∃ f ∈ F, ∃ s, t = s⁻¹ * f * τ s := by sorry
