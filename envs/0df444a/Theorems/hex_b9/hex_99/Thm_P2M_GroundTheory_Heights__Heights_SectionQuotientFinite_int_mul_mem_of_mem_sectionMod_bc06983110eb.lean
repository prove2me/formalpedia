-- Prove2me | Theorems.hex_b9.hex_99.Thm_P2M_GroundTheory_Heights__Heights_SectionQuotientFinite_int_mul_mem_of_mem_sectionMod_bc06983110eb
-- name    : P2M_GroundTheory_Heights__Heights_SectionQuotientFinite_int_mul_mem_of_mem_sectionMod_bc06983110eb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:35:05.036247+00:00
-- url     : https://prove2.me/theorems/b999ac48-01ce-562e-8a48-6271cda80377
-- title:
--   P2 M Ground Theory Heights  Heights Section Quotient Finite int mul mem of mem section Mod bc06983110eb: P2 M Ground Theory Heights  Heights Section Quotient Finite int mul mem of mem section Mod bc06
-- statement:
--   The P2 M Ground Theory Heights  Heights Section Quotient Finite int mul mem of mem section Mod bc06983110eb construction uses the P2 M Ground Theory Heights  Heights Section Quotient Finite int mul mem of mem section Mod bc06983110eb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PSectionQuotFinite.lean#L38-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PSectionQuotFinite.lean#L38-L67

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

theorem P2M_GroundTheory_Heights__Heights_SectionQuotientFinite_int_mul_mem_of_mem_sectionMod_bc06983110eb (hy : IsArithVar (mCoordIdeal y) 1) {D : ℤ}
    (hD : ∀ t : T, (D : K') * y ⟨(), t⟩ ∈ integralClosure ℤ K') {m : K'} (hm : m ∈ sectionMod y) :
    (D : K') * m ∈ integralClosure ℤ K' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SectionQuotientFinite».«int_mul_mem_of_mem_sectionMod» := P2M_GroundTheory_Heights__Heights_SectionQuotientFinite_int_mul_mem_of_mem_sectionMod_bc06983110eb
