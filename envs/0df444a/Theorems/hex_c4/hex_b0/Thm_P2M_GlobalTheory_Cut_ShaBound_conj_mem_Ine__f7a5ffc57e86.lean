-- Prove2me | Theorems.hex_c4.hex_b0.Thm_P2M_GlobalTheory_Cut_ShaBound_conj_mem_Ine__f7a5ffc57e86
-- name    : P2M_GlobalTheory_Cut_ShaBound_conj_mem_Ine__f7a5ffc57e86
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T05:54:32.681518+00:00
-- url     : https://prove2.me/theorems/c4b0c03e-14b7-568e-9b06-fceef4dc1465
-- title:
--   P2 M Global Theory Cut Sha Bound conj mem Ine  f7a5ffc57e86: P2 M Global Theory Cut Sha Bound conj mem Ine  f7a5ffc57e86
-- statement:
--   The P2 M Global Theory Cut Sha Bound conj mem Ine  f7a5ffc57e86 construction uses the P2 M Global Theory Cut Sha Bound conj mem Ine  f7a5ffc57e86 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthCyclotomicBlockCocyclesLeSha.lean#L170-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthCyclotomicBlockCocyclesLeSha.lean#L170-L186

import Mathlib
import Definitions.hex_17.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LenCob
import Definitions.hex_91.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ActDEqOfEqOne
import Definitions.hex_12.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCyclotomicBlockCocyclesLeSha
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Cut
open Formalism.GaloisCohomology Pointwise
open GlobalTheory GlobalTheory.Cut GlobalTheory.Cut.ShaBound
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]

theorem P2M_GlobalTheory_Cut_ShaBound_conj_mem_Ine__f7a5ffc57e86 {A : ValuationSubring Ω} {g σ : G F Ω} (hσ : σ ∈ Ine (F := F) (g • A)) :
    g⁻¹ * σ * g ∈ Ine (F := F) A := by sorry

alias «GlobalTheory».«Cut».«ShaBound».«conj_mem_Ine'» := P2M_GlobalTheory_Cut_ShaBound_conj_mem_Ine__f7a5ffc57e86
