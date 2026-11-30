-- Prove2me | Theorems.hex_a3.hex_27.Thm_GlobalTheory_TameTauConj_conj_mem_Ine_of_mem_Ine_smul
-- name    : GlobalTheory.TameTauConj.conj_mem_Ine_of_mem_Ine_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T22:07:10.192001+00:00
-- url     : https://prove2.me/theorems/a327403c-11c0-4c6d-8a42-79ea016e9eec
-- title:
--   Tame Tau Conj: conj mem Ine of mem Ine smul
-- statement:
--   The Tame Tau Conj construction uses the conj mem Ine of mem Ine smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TameRepConjugateInertia.lean#L13-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TameRepConjugateInertia.lean#L13-L35

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_19.hex_c2.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingHomOfBaseOrderToFraction
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_80.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootEqOfClose
import Definitions.hex_33.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameRepConjugateInertia
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2
open scoped Pointwise
open GlobalTheory GlobalTheory.TameTauConj
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]

theorem GlobalTheory.TameTauConj.conj_mem_Ine_of_mem_Ine_smul [IsAlgClosure E Ω] {A : ValuationSubring Ω} {g σ : G E Ω}
    (hσ : σ ∈ Ine (F := E) (g • A)) : g⁻¹ * σ * g ∈ Ine (F := E) A := by sorry
