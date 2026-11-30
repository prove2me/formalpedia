-- Prove2me | Theorems.hex_db.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_SectionQuotientFinite_exists_int_mul_coord_mem_0571dba698ad
-- name    : P2M_GroundTheory_Heights__Heights_SectionQuotientFinite_exists_int_mul_coord_mem_0571dba698ad
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:36:37.036578+00:00
-- url     : https://prove2.me/theorems/db2c6fde-e044-585c-a1ca-ca559165d603
-- title:
--   P2 M Ground Theory Heights  Heights Section Quotient Finite exists int mul coord mem 0571dba698ad: P2 M Ground Theory Heights  Heights Section Quotient Finite exists int mul coord mem 0571dba698ad
-- statement:
--   The P2 M Ground Theory Heights  Heights Section Quotient Finite exists int mul coord mem 0571dba698ad construction uses the P2 M Ground Theory Heights  Heights Section Quotient Finite exists int mul coord mem 0571dba698ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PSectionQuotFinite.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PSectionQuotFinite.lean#L30-L36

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

theorem P2M_GroundTheory_Heights__Heights_SectionQuotientFinite_exists_int_mul_coord_mem_0571dba698ad : ∃ D : ℤ, D ≠ 0 ∧ ∀ t : T, (D : K') * y ⟨(), t⟩ ∈ integralClosure ℤ K' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SectionQuotientFinite».«exists_int_mul_coord_mem» := P2M_GroundTheory_Heights__Heights_SectionQuotientFinite_exists_int_mul_coord_mem_0571dba698ad
