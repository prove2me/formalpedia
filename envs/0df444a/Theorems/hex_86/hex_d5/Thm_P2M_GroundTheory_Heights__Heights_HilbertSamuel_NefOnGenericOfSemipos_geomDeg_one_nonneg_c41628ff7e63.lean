-- Prove2me | Theorems.hex_86.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefOnGenericOfSemipos_geomDeg_one_nonneg_c41628ff7e63
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefOnGenericOfSemipos_geomDeg_one_nonneg_c41628ff7e63
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:09:48.6531+00:00
-- url     : https://prove2.me/theorems/86d5a14c-e211-551b-9786-1d4c0b644342
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Nef On Generic Of Semipos geom Deg one nonneg c41628ff7e63: P2 M Ground Theory Heights  Heights Hilbert Samuel Nef On Generic Of Semipos geom Deg one
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Nef On Generic Of Semipos geom Deg one nonneg c41628ff7e63 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Nef On Generic Of Semipos geom Deg one nonneg c41628ff7e63 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNefOnGenericOfSemipos.lean#L57-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNefOnGenericOfSemipos.lean#L57-L69

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_06.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterOsgood
import Definitions.hex_9b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFS
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_32.hex_f9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FrechetDerivEvaluation
import Definitions.hex_7f.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefOnGenericOfSemipos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.NefOnGenericOfSemipos
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefOnGenericOfSemipos_geomDeg_one_nonneg_c41628ff7e63 {P P0 W : Ideal (MRing ι)} {A : HermLine ι} (hP0 : P0 ≤ P)
    (hs : IsSemipositiveRel P0 P A) (hPW : P ≤ W) : 0 ≤ geomDeg W A 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«NefOnGenericOfSemipos».«geomDeg_one_nonneg» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefOnGenericOfSemipos_geomDeg_one_nonneg_c41628ff7e63
