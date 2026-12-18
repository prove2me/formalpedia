-- Prove2me | Theorems.hex_c8.hex_91.Thm_GlobalTheory_RowTest_ColField_repr_mem_of_coeff_mem
-- name    : GlobalTheory.RowTest.ColField.repr_mem_of_coeff_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T02:53:27.122754+00:00
-- url     : https://prove2.me/theorems/c891a02b-9a82-5cd1-9bc7-0cd5aac22d8a
-- title:
--   Col Field: repr mem of coeff mem
-- statement:
--   The Col Field construction uses the repr mem of coeff mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TopRowNormalisedKernelChainPreservesCoeffs.lean#L37-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TopRowNormalisedKernelChainPreservesCoeffs.lean#L37-L86

import Mathlib
import Definitions.hex_e4.hex_db.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_FormulaAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_fa.hex_84.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkMapInitMinor
import Definitions.hex_3d.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicReadingDecoratedLatticeForms
import Definitions.hex_07.hex_76.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MemHalfCosetSelf
import Definitions.hex_c3.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TopRowNormalisedKernelChainPreservesCoeffs
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest Formalism.IndefR.WeilFull GlobalTheory.RowClaim
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RowTest GlobalTheory.RowTest.ColField
open MvPolynomial
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {ι : Type} [Fintype ι] {n : ℕ}

theorem GlobalTheory.RowTest.ColField.repr_mem_of_coeff_mem (A : Subfield ℂ) (lam : ι → DomWeight n) (v : VV ℂ lam)
    (h : ∀ m, coeff m (v : Pol ℂ ι n) ∈ A) (i : VVIdx lam) : (bVV ℂ lam).repr v i ∈ A := by sorry
