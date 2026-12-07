-- Prove2me | Theorems.hex_d8.hex_a7.Thm_PositivityTheory_AdelicQuotientData_PKLt1_law
-- name    : PositivityTheory.AdelicQuotientData.PKLt1.law
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:28:09.804511+00:00
-- url     : https://prove2.me/theorems/d8a7cd57-75dc-5102-9a39-457358506443
-- title:
--   PKLt1: law
-- statement:
--   The PKLt1 construction uses the law property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/UnipotentZeroOfLevel.lean#L163-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/UnipotentZeroOfLevel.lean#L163-L194

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_a9.hex_5e.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_UnipotentZeroOfLevel
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_d5.hex_7c.Thm_GlobalTheory_LGrp_LeviDatum_IndSpace_law
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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
open PositivityTheory.AdelicQuotientData.PKLt1
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {m k : ℕ}

theorem PositivityTheory.AdelicQuotientData.PKLt1.law (hG0 : jumpWindows.G0) (hK5e : CornerEmbedding) (hK5a : TransformsEmbedding) (hK7 : K7) (hK8a : LocalHeckeAlgebra) (hk : 1 ≤ k) (hkm : k < m)
    {ψ : AddChar (Ad E) ℂ} (hψ : StdPsi ψ) {S : Finset (Pl E)} (hS : ∀ w, w ∉ S → Cond ψ w)
    {ι : GA E k →* GA E m} (hι : IsEmb ι) (α : Off E S → Fin m → ℂˣ) (α' : Off E S → Fin k → ℂˣ)
    {φ : XB E m} (hφ : Good ψ (m - 1) (φ : GA E m → ℂ))
    (hsat : ∀ w : Off E S, SatFn w.1 (Finset.univ.val.map (α w)) φ) {φ' : XB E k}
    (hφ' : Good ψ (k - 1) (φ' : GA E k → ℂ)) (hsat' : ∀ w : Off E S, SatFn w.1 (Finset.univ.val.map (α' w)) φ') :
    LawOff S (PW ψ (fun g => pT ψ k (m - k) φ (ι g)) φ') (aLoc α α') := by sorry
