-- Prove2me | Theorems.hex_8f.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_SectionQuotientFinite_exists_nat_mul_mem_span_0ca384afde11
-- name    : P2M_GroundTheory_Heights__Heights_SectionQuotientFinite_exists_nat_mul_mem_span_0ca384afde11
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:36:40.29425+00:00
-- url     : https://prove2.me/theorems/8f4f9257-8ca2-5bfd-84d4-6d8e1d75e8e2
-- title:
--   P2 M Ground Theory Heights  Heights Section Quotient Finite exists nat mul mem span 0ca384afde11: P2 M Ground Theory Heights  Heights Section Quotient Finite exists nat mul mem span 0ca384afde11
-- statement:
--   The P2 M Ground Theory Heights  Heights Section Quotient Finite exists nat mul mem span 0ca384afde11 construction uses the P2 M Ground Theory Heights  Heights Section Quotient Finite exists nat mul mem span 0ca384afde11 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PSectionQuotFinite.lean#L93-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PSectionQuotFinite.lean#L93-L111

import Mathlib
import Definitions.hex_9d.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsVertRIndexSteps
import Definitions.hex_e9.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCurveCharts
import Definitions.hex_69.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PVertRIndex
import Definitions.hex_e2.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PSectionIndexNorm
import Definitions.hex_72.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PSectionQuotFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField IsDedekindDomain
noncomputable section
open GroundTheory.Heights₂.Heights.SectionQuotientFinite
variable {T : Type} [Fintype T] {K' : Type} [Field K'] [NumberField K'] (y : (Σ _ : Unit, T) → K')

theorem P2M_GroundTheory_Heights__Heights_SectionQuotientFinite_exists_nat_mul_mem_span_0ca384afde11 (hy : IsArithVar (mCoordIdeal y) 1) {s : MRing (fun _ : Unit => T)}
    (hs : IsMultiHomog s (fun _ => 1)) (hsP : s ∉ mCoordIdeal y) {m : K'} (hm : m ∈ sectionMod y) :
    ∃ n : ℕ, n ≠ 0 ∧ (n : K') * m ∈ Submodule.span (curveRing y) {aeval y s} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SectionQuotientFinite».«exists_nat_mul_mem_span» := P2M_GroundTheory_Heights__Heights_SectionQuotientFinite_exists_nat_mul_mem_span_0ca384afde11
