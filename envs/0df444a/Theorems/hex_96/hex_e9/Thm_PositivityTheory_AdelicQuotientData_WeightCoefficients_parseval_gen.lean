-- Prove2me | Theorems.hex_96.hex_e9.Thm_PositivityTheory_AdelicQuotientData_WeightCoefficients_parseval_gen
-- name    : PositivityTheory.AdelicQuotientData.WeightCoefficients.parseval_gen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T20:21:25.884499+00:00
-- url     : https://prove2.me/theorems/96e99e37-e411-5cdf-8cda-bfcceef6da43
-- title:
--   Weight Coefficients: parseval gen
-- statement:
--   The Weight Coefficients construction uses the parseval gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/WeightCoefficients.lean#L137-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/WeightCoefficients.lean#L137-L148

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_0d.hex_bf.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_WeightCoefficients
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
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
open PositivityTheory.AdelicQuotientData.WeightCoefficients
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}
variable {ψ : AddChar (Ad E) ℂ}

theorem PositivityTheory.AdelicQuotientData.WeightCoefficients.parseval_gen (hP0 : P0) (hψ : StdPsi ψ) {m : ℕ} {f φ : GA E k → ℂ} (hf : Pre ψ m f) (hφ : Pre ψ m φ)
    (g : GA E k) :
    HasSum (fun ξ : UnipotentBlockColumnIndex k m m → E => coefF ψ m ξ f g * conj (coefF ψ m ξ φ g))
      (∫ x in vecDomain E (UnipotentBlockColumnIndex k m m), f (blkU x * g) * conj (φ (blkU x * g)) ∂vecMeasure E (UnipotentBlockColumnIndex k m m)) := by sorry
