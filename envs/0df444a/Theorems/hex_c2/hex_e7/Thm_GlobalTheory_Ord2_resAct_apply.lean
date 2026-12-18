-- Prove2me | Theorems.hex_c2.hex_e7.Thm_GlobalTheory_Ord2_resAct_apply
-- name    : GlobalTheory.Ord2.resAct_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T10:13:21.605177+00:00
-- url     : https://prove2.me/theorems/c2e7dc5b-b7f2-5c6e-b5f9-528123bda21b
-- title:
--   Ord2: res Act apply
-- statement:
--   The Ord2 construction uses the res Act apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ResPlaneSmulEqZero.lean#L115-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ResPlaneSmulEqZero.lean#L115-L116

import Mathlib
import Definitions.hex_98.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowMulMemAdd
import Definitions.hex_8b.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoLevFacts
import Definitions.hex_12.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResPlaneSmulEqZero
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory GlobalTheory.Ord2
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Ord2.resAct_apply (c : Coef l) (W : R2 Ω l) (hO : ∀ s i j, mat W s i j ∈ c.O) (s : G ℚ Ω) (m : ResPlane c) :
    resAct c W hO s m = (wRed c W s *ᵥ (m : Fin 2 → ResL c) : Fin 2 → ResL c) := by sorry
