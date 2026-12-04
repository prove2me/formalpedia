-- Prove2me | Theorems.hex_6a.hex_e8.Thm_GlobalTheory_TwExportSup_twistTheorem_allPowers_of_selmer_supLattice
-- name    : GlobalTheory.TwExportSup.twistTheorem_allPowers_of_selmer_supLattice
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:09:58.144302+00:00
-- url     : https://prove2.me/theorems/6ae8c2cd-8363-5d0d-9775-afb7fdb40cb0
-- title:
--   Tw Export Sup: twist Theorem all Powers of selmer sup Lattice
-- statement:
--   The Tw Export Sup construction uses the twist Theorem all Powers of selmer sup Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TwistTheoremAllPowersOfSelmerSupLattice.lean#L24-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TwistTheoremAllPowersOfSelmerSupLattice.lean#L24-L40

import Mathlib
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_84.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalOneSubOne
import Definitions.hex_3c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedSelmerLengthsEqDeterminantValuation
import Definitions.hex_86.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisTwistedSelmerAuxprimesOfMatrixAndBounds
import Definitions.hex_dc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleIndexBoundAllPowersOfConditions
import Definitions.hex_31.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExportAllOfSixInputs
import Definitions.hex_1b.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentOfCommStatement
import Definitions.hex_9d.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmIntOfSupLawsStatement
import Definitions.hex_7d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmT3OfHeckeSemisimpleStatement
import Definitions.hex_4e.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistTheoremAllPowersOfSelmerSupLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LiftLeaf GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw Formalism.BasicNotions Formalism.MainNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.TwExportSup

theorem GlobalTheory.TwExportSup.twistTheorem_allPowers_of_selmer_supLattice :
    ∀ (D : D7) (E : IntegralHeckeForms.XD D) (N0 : D.ntw.Tw → ℕ), ThmS (BlochKatoReduction.bk0 D) → ResidualBoundOddPrimes (BlochKatoReduction.bk0 D) → ThmC (BlochKatoReduction.bk0 D) →
      BlochKatoReduction.Gen.AdmACD (BlochKatoReduction.bk0 D) N0 → DelUTie D.nexp → ThURel D.nexp → HkComm D → OffRange D → AllGood D.nexp →
      BlochKatoReduction.Gen.adm8 D.ntw D.nexp → SupG D → SupFull D → SupHk D → UnivSup D E → TypeKept E → CommG D →
      IntegralHeckeForms.admT4 D.nexp E → IntegralHeckeForms.TwistedSeriesSpecialisation D.nexp → D.nexp.sig_all → HkSS D →
      ∀ i, D.ntw.NonzeroIndexPlace i → goodTwistExistsAllCoprimePowers D.nexp (BlochKatoReduction.bk0 D) E N0 i := by sorry
