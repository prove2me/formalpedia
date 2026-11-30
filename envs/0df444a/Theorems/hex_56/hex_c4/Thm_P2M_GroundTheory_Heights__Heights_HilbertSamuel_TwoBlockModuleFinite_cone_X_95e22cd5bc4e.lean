-- Prove2me | Theorems.hex_56.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockModuleFinite_cone_X_95e22cd5bc4e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockModuleFinite_cone_X_95e22cd5bc4e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:03:48.533543+00:00
-- url     : https://prove2.me/theorems/56c46349-72f9-5056-bae9-f7ad00b6c0d1
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Module Finite cone X 95e22cd5bc4e: P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Module Finite cone X 95e22cd5bc4e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Module Finite cone X 95e22cd5bc4e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Module Finite cone X 95e22cd5bc4e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockModuleFinite.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockModuleFinite.lean#L23-L25

import Mathlib
import Definitions.hex_12.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockModuleFinite
import Definitions.hex_b4.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockCycleExpand
import Definitions.hex_40.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PCoordArithOfFnField
import Definitions.hex_4a.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockFnField
import Definitions.hex_cf.hex_e9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsHomogeneousGrL
import Definitions.hex_1c.hex_40.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_TwoLeKrullDimOfRelevantPrime
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_3a.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockModuleFinite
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockModuleFinite
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockModuleFinite_cone_X_95e22cd5bc4e (x x' : Ix κ → Ω) (p : Σ k, FinTwoTypeFamily κ k) :
    mConeMap (pair x x') (X p : MRing (FinTwoTypeFamily κ)) = MvPolynomial.C (pair x x' p) * X p.1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«TwoBlockModuleFinite».«cone_X» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockModuleFinite_cone_X_95e22cd5bc4e
