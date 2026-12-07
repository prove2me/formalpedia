-- Prove2me | Theorems.hex_a0.hex_94.Thm_PositivityTheory_AdelicQuotientData_PKEq1_law_sph
-- name    : PositivityTheory.AdelicQuotientData.PKEq1.law_sph
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:29:36.990429+00:00
-- url     : https://prove2.me/theorems/a0940961-8066-55fa-aea2-974b3c0fd593
-- title:
--   PKEq1: law sph
-- statement:
--   The PKEq1 construction uses the law sph property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/KernelEqualityFirstOf.lean#L320-L339
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/KernelEqualityFirstOf.lean#L320-L339

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_21.hex_db.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_KernelEqualityFirstOf
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.PKEq1
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}
open scoped ValuativeRel

theorem PositivityTheory.AdelicQuotientData.PKEq1.law_sph (hK8a : LocalHeckeAlgebra) (hk : 1 ≤ k) {S : Finset (Pl E)} (α α' : Off E S → Fin k → ℂˣ) (w : Off E S)
    {χ : AddChar (w.1.adicCompletion E) ℂ} (hχ : PositivityTheory.JacquetShalikaLocal.PsiOK χ)
    {n κ : GL (Fin k) (w.1.adicCompletion E)} (hn : n ∈ Iwasawa.unipotent _ k) (hκ : κ ∈ GLnLocal.integralGL _ k)
    (l : Fin k → ℤ) (hl : 0 ≤ l ⟨k - 1, by omega⟩) :
    sphericalWhittaker χ (α w) (n * Iwasawa.torusPow (w.1.adicCompletion E) k l * κ) *
      conj (sphericalWhittaker χ (α' w) (n * Iwasawa.torusPow (w.1.adicCompletion E) k l * κ)) = aLoc α α' w l := by sorry
