-- Prove2me | Theorems.hex_62.hex_b3.Thm_PositivityTheory_AdelicQuotientData_PKLt1_pos
-- name    : PositivityTheory.AdelicQuotientData.PKLt1.pos
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T20:14:14.953735+00:00
-- url     : https://prove2.me/theorems/62b31185-5660-568f-aeee-b8b4e65d368d
-- title:
--   PKLt1: pos
-- statement:
--   The PKLt1 construction uses the pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/UnipotentZeroOfLevel.lean#L209-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/UnipotentZeroOfLevel.lean#L209-L258

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_a9.hex_5e.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_UnipotentZeroOfLevel
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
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
open PositivityTheory.AdelicQuotientData.PKLt1
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {m k : ℕ}

theorem PositivityTheory.AdelicQuotientData.PKLt1.pos (hG0 : jumpWindows.G0) (hP2 : P2) (hD0 : D0) (hC0 : C0) (hK5e : CornerEmbedding) (hK5a : TransformsEmbedding) (hk : 1 ≤ k) (hkm : k < m)
    {ψ : AddChar (Ad E) ℂ} (hψ : StdPsi ψ) {S : Finset (Pl E)} {ι : GA E k →* GA E m} (hι : IsEmb ι) {u : ℝ}
    {φ' : XB E k} {U' : Set (GA E k)}
    (hU'p : ∀ c ∈ U', 1 / 2 ≤ Dt c ∧ Dt c ≤ 2 ∧ 0 < (conj (Wh ψ φ' c) * (Dt c : ℂ) ^ ((u : ℂ) * Complex.I)).re)
    {U : Set (GA E m)} (hUU : ∀ g, ι g ∈ U → g ∈ U') {φ : XB E m} (hφ : Good ψ (m - 1) (φ : GA E m → ℂ))
    (hb : ∃ C, C ⊆ U ∧ (∀ c ∈ C, GlobalTheory k c) ∧ Bump ψ S (fun g => InS S g ∧ Mir k g) C (Wh ψ φ))
    (hφ' : Good ψ (k - 1) (φ' : GA E k → ℂ)) (hsph : SphOff S (PW ψ (fun g => pT ψ k (m - k) φ (ι g)) φ')) :
    ∃ a b : ℝ, 0 < a ∧ ∀ g ∈ G0 S, PW ψ (fun g => pT ψ k (m - k) φ (ι g)) φ' g ≠ 0 →
      a ≤ Dt g ∧ Dt g ≤ b ∧
        0 ≤ (PW ψ (fun g => pT ψ k (m - k) φ (ι g)) φ' g * (Dt g : ℂ) ^ ((u : ℂ) * Complex.I)).re := by sorry
