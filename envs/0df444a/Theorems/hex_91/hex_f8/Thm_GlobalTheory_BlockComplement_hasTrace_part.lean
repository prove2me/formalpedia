-- Prove2me | Theorems.hex_91.hex_f8.Thm_GlobalTheory_BlockComplement_hasTrace_part
-- name    : GlobalTheory.BlockComplement.hasTrace_part
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:31:10.651613+00:00
-- url     : https://prove2.me/theorems/91f87c27-d4f5-5c1d-812a-2316a54b62c9
-- title:
--   Block Complement: has Trace part
-- statement:
--   The Block Complement construction uses the has Trace part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SemisimpleOfInjective.lean#L477-L534
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SemisimpleOfInjective.lean#L477-L534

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
variable (D : D7)
variable {D}

theorem GlobalTheory.BlockComplement.hasTrace_part (hG : GaloisRepsCusp D) (i : D.nd.Loc) (hμ : D.naut.csd (muEta D.naut i))
    (hμ' : ∀ τ, ∀ z ∈ D.naut.infG (muEta D.naut i) τ,
      ∃ k : ℤ, z = (k : ℂ) + ((D.R.nV : ℂ) - (D.R.t : ℕ)) / 2)
    (p : Part D.naut.CG) (ha : 1 ≤ p.a) (hc : D.naut.csd p.π)
    (hp : ∀ τ, (D.naut.infG p.π τ).Nodup ∧
      ∀ z ∈ D.naut.infG p.π τ, ∃ k : ℤ, z = (k : ℂ) + ((D.R.nV : ℂ) - p.d) / 2) :
    HasTrace D.naut i fun w =>
      sumPart D.naut p w * ((normV w : ℕ) : ℂ) ^ ((((1 - (D.R.nV : ℝ)) / 2 : ℝ)) : ℂ) := by sorry
