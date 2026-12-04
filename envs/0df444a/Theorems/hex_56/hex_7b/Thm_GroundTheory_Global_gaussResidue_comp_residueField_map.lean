-- Prove2me | Theorems.hex_56.hex_7b.Thm_GroundTheory_Global_gaussResidue_comp_residueField_map
-- name    : GroundTheory.Global.gaussResidue_comp_residueField_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:09:31.767595+00:00
-- url     : https://prove2.me/theorems/567bdd6d-9c3e-5316-b63c-02132bd9812f
-- title:
--   Global: gauss Residue comp residue Field map
-- statement:
--   The Global construction uses the gauss Residue comp residue Field map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionComp.lean#L143-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionComp.lean#L143-L148

import Mathlib
import Definitions.hex_b0.hex_29.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionIsogeny
import Definitions.hex_cd.hex_e5.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
noncomputable section
open IsLocalRing Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian
open scoped Polynomial.Bivariate
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
omit [IsFractionRing 𝒪 K]

theorem GroundTheory.Global.gaussResidue_comp_residueField_map :
    (gaussResidue W).comp (ResidueField.map (algebraMap 𝒪 (gaussRing W))) =
      algebraMap (ResidueField 𝒪) (W.map (residue 𝒪)).toAffine.FunctionField := by sorry
