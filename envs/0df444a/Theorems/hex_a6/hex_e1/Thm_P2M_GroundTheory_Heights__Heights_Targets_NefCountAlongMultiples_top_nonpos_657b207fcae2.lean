-- Prove2me | Theorems.hex_a6.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_Targets_NefCountAlongMultiples_top_nonpos_657b207fcae2
-- name    : P2M_GroundTheory_Heights__Heights_Targets_NefCountAlongMultiples_top_nonpos_657b207fcae2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T23:19:12.148662+00:00
-- url     : https://prove2.me/theorems/a6e178ef-d05b-50f0-a41d-afaaf002520e
-- title:
--   P2 M Ground Theory Heights  Heights Targets Nef Count Along Multiples top nonpos 657b207fcae2: P2 M Ground Theory Heights  Heights Targets Nef Count Along Multiples top nonpos 657b207fcae2
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Nef Count Along Multiples top nonpos 657b207fcae2 construction uses the P2 M Ground Theory Heights  Heights Targets Nef Count Along Multiples top nonpos 657b207fcae2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PNefCountAlongMultiples.lean#L211-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PNefCountAlongMultiples.lean#L211-L233

import Mathlib
import Definitions.hex_6c.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNefCountAlongMultiples
import Definitions.hex_46.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsAmpleCountAlongMultiples
import Definitions.hex_31.hex_9c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNefCountDimZero
import Definitions.hex_2b.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenDegGeomDeg
import Definitions.hex_9b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PConstantShift
import Definitions.hex_dd.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsSemipositiveRelConstShift
import Definitions.hex_fc.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CharacterNondegenerate
import Definitions.hex_96.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CoeffLeOfEvalLeMul
import Definitions.hex_9f.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PNefCountAlongMultiples
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.NefCountAlongMultiples

theorem P2M_GroundTheory_Heights__Heights_Targets_NefCountAlongMultiples_top_nonpos_657b207fcae2 (hG2 : G2.Statement) (hAC : AmpleCountAlongMultiples.Statement)
    (hGD : GenDegGeomDeg.Statement) (hPk : PackingStatement) (hN : ShiftNefBig.Statement)
    (hV : ShiftVolumeBound.Statement) (hI : ShiftIntersectionPolynomial.Statement)
    (hG : ShiftDegreePolynomial.Statement)
    {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
    {y : (Σ k, ι k) → Ω} {D : ℕ} {A : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι} {P0 : Ideal (MRing ι)}
    {II : IntersectionSystem} (hD : 1 ≤ D) (hII : IsIntersectionSystem II)
    (har : IsArithVar (mCoordIdeal y) (D + 1)) (hb : Birational y) (hP0 : P0 ≤ mCoordIdeal y)
    (hs : IsSemipositiveRel P0 (mCoordIdeal y) A) (hnef : NefOnFibres (mCoordIdeal y) A.a)
    (hc : IsConjInvariantH A) (hdeg : genDeg (mCoordIdeal y) D A.a ≤ 0) :
    II K ι (mCoordIdeal y) (D + 1) (fun _ => A) ≤ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«NefCountAlongMultiples».«top_nonpos» := P2M_GroundTheory_Heights__Heights_Targets_NefCountAlongMultiples_top_nonpos_657b207fcae2
