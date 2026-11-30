-- Prove2me | Theorems.hex_71.hex_39.Thm_P2M_GroundTheory_Heights__Heights_SectionQuotientFinite_isTorsion_faa70a13bf82
-- name    : P2M_GroundTheory_Heights__Heights_SectionQuotientFinite_isTorsion_faa70a13bf82
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:35:06.823049+00:00
-- url     : https://prove2.me/theorems/71391ce4-4c2a-5bf7-870f-deb83d4edd73
-- title:
--   P2 M Ground Theory Heights  Heights Section Quotient Finite is Torsion faa70a13bf82: P2 M Ground Theory Heights  Heights Section Quotient Finite is Torsion faa70a13bf82
-- statement:
--   The P2 M Ground Theory Heights  Heights Section Quotient Finite is Torsion faa70a13bf82 construction uses the P2 M Ground Theory Heights  Heights Section Quotient Finite is Torsion faa70a13bf82 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PSectionQuotFinite.lean#L113-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PSectionQuotFinite.lean#L113-L121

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

theorem P2M_GroundTheory_Heights__Heights_SectionQuotientFinite_isTorsion_faa70a13bf82 (hy : IsArithVar (mCoordIdeal y) 1) {s : MRing (fun _ : Unit => T)}
    (hs : IsMultiHomog s (fun _ => 1)) (hsP : s ∉ mCoordIdeal y) (q : sectionQuot y (aeval y s)) :
    ∃ n : ℕ, n ≠ 0 ∧ n • q = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SectionQuotientFinite».«isTorsion» := P2M_GroundTheory_Heights__Heights_SectionQuotientFinite_isTorsion_faa70a13bf82
