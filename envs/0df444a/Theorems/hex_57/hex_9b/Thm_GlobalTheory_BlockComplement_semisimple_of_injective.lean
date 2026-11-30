-- Prove2me | Theorems.hex_57.hex_9b.Thm_GlobalTheory_BlockComplement_semisimple_of_injective
-- name    : GlobalTheory.BlockComplement.semisimple_of_injective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:24:15.901061+00:00
-- url     : https://prove2.me/theorems/579b195d-3635-4fd3-a2e8-86f2ef240bba
-- title:
--   Block Complement: semisimple of injective
-- statement:
--   The Block Complement construction uses the semisimple of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SemisimpleOfInjective.lean#L79-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SemisimpleOfInjective.lean#L79-L102

import Mathlib
import Definitions.hex_0a.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BlockComplementLattice
import Definitions.hex_b9.hex_dd.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_CongruenceMaxGalois
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_c5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEigenvectorOfTraceEqAddCharacter
import Definitions.hex_c5.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMatrixOfSaturated
import Definitions.hex_2b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowLeSpan
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BlockComplement
open GlobalTheory.IndefiniteRowSideFullHecke.BlockRepresentationsSemisimple Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
variable {K Γ : Type} [Field K] [Group Γ]

theorem GlobalTheory.BlockComplement.semisimple_of_injective {V V' : Type} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
    {ρ : Representation K Γ V} {ρ' : Representation K Γ V'} (h : ρ.IsSemisimpleRepresentation)
    (j : V' →ₗ[K] V) (hj : Function.Injective j) (he : ∀ g v, j (ρ' g v) = ρ g (j v)) :
    ρ'.IsSemisimpleRepresentation := by sorry
