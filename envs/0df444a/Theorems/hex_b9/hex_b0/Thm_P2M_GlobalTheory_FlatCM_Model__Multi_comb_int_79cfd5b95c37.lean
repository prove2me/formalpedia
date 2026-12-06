-- Prove2me | Theorems.hex_b9.hex_b0.Thm_P2M_GlobalTheory_FlatCM_Model__Multi_comb_int_79cfd5b95c37
-- name    : P2M_GlobalTheory_FlatCM_Model__Multi_comb_int_79cfd5b95c37
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:47:31.203713+00:00
-- url     : https://prove2.me/theorems/b9b0cd84-3746-504d-8d92-4d6d3a56a1e2
-- title:
--   P2 M Global Theory Flat CM Model  Multi comb int 79cfd5b95c37: P2 M Global Theory Flat CM Model  Multi comb int 79cfd5b95c37
-- statement:
--   The P2 M Global Theory Flat CM Model  Multi comb int 79cfd5b95c37 construction uses the P2 M Global Theory Flat CM Model  Multi comb int 79cfd5b95c37 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsGramOneZero.lean#L41-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsGramOneZero.lean#L41-L48

import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_b0.hex_76.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_DimPosOfHasType
import Definitions.hex_42.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGramOneZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlatCM GlobalTheory.FlatCM.Model
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CM
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
omit [NumberField K]

theorem P2M_GlobalTheory_FlatCM_Model__Multi_comb_int_79cfd5b95c37 {m : ℕ} (b : Fin m → V) (c : Matrix (Fin m) (Fin m) (𝓞 K)) :
    exteriorPower.ιMulti K m (fun i => ∑ j, c i j • b j) = algebraMap (𝓞 K) K c.det • exteriorPower.ιMulti K m b := by sorry

alias «GlobalTheory».«FlatCM».«Model».«ιMulti_comb_int» := P2M_GlobalTheory_FlatCM_Model__Multi_comb_int_79cfd5b95c37
