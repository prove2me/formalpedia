-- Prove2me | Theorems.hex_b9.hex_57.Thm_P2M_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_OrbitSumPf_gmap_inv_gmap__bce5ffe05ec6
-- name    : P2M_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_OrbitSumPf_gmap_inv_gmap__bce5ffe05ec6
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:23:01.274055+00:00
-- url     : https://prove2.me/theorems/b9579a5d-5764-5755-889e-02dccf8cd61e
-- title:
--   P2 M PI Unitary Group Mass Formula Cnt Formula Rows Mass W Orbit Sum Pf gmap inv gmap  bce5ffe05ec6: P2 M PI Unitary Group Mass Formula Cnt Formula Rows Mass W Orbit Sum Pf gmap inv gmap  bce5ffe05ec6
-- statement:
--   The P2 M PI Unitary Group Mass Formula Cnt Formula Rows Mass W Orbit Sum Pf gmap inv gmap  bce5ffe05ec6 construction uses the P2 M PI Unitary Group Mass Formula Cnt Formula Rows Mass W Orbit Sum Pf gmap inv gmap  bce5ffe05ec6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/OrthogonalLatticeMapExtension.lean#L100-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/OrthogonalLatticeMapExtension.lean#L100-L109

import Mathlib
import Definitions.hex_7b.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OrthogonalLatticeSameGenus
import Definitions.hex_04.hex_a9.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_FiniteRepSetOfOrtho
import Definitions.hex_f2.hex_1a.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_AutSubApplyMem
import Definitions.hex_a1.hex_38.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsSmulMem
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_24.hex_f8.Def_Formalism_HermitianLattices_HermitianLatticesProofs_AutFinite
import Definitions.hex_ed.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OrthogonalLatticeMapExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
open Formalism.HermitianLattices.Ext.L3
open PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.OrbitSumPf
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {V1 : Type} [AddCommGroup V1] [Module K V1] [FiniteDimensional K V1] [Module (𝓞 K) V1]
  [IsScalarTower (𝓞 K) K V1]
variable {h1 : V1 →ₗ⋆[K] V1 →ₗ[K] K} {z : V1}
variable (hz0 : h1 z z ≠ 0)

theorem P2M_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_OrbitSumPf_gmap_inv_gmap__bce5ffe05ec6 {W : Type} [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
    (a : W ≃ₗ[K] W) (N : Submodule (𝓞 K) W) : Formalism.HermitianLatticesTheory.gmap a⁻¹ (Formalism.HermitianLatticesTheory.gmap a N) = N := by sorry

alias «PI».«UnitaryGroupMassFormula».«CntFormula».«RowsMassW».«OrbitSumPf».«gmap_inv_gmap'» := P2M_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_OrbitSumPf_gmap_inv_gmap__bce5ffe05ec6
