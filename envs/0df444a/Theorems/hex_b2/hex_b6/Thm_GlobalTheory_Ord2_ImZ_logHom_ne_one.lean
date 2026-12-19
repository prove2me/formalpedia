-- Prove2me | Theorems.hex_b2.hex_b6.Thm_GlobalTheory_Ord2_ImZ_logHom_ne_one
-- name    : GlobalTheory.Ord2.ImZ.logHom_ne_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T06:35:34.521933+00:00
-- url     : https://prove2.me/theorems/b2b6c601-1aa7-5e79-a11b-e10176302a64
-- title:
--   Im Z: log Hom ne one
-- statement:
--   The Im Z construction uses the log Hom ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsKerRepCyclotomicNeOneNormalForm.lean#L89-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsKerRepCyclotomicNeOneNormalForm.lean#L89-L130

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_d8.hex_91.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HomPadicIntTrivialOfIrreducibleCompactRepStatement
import Definitions.hex_89.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormUnitPowSubOne
import Definitions.hex_f7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsKerRepCyclotomicNeOneNormalForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.ImZ
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Ord2.ImZ.logHom_ne_one (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (hl : l ≠ 2) :
    ∃ σ : G ℚ Ω, logHom (cycZ ℚ Ω l σ) ≠ 1 := by sorry
