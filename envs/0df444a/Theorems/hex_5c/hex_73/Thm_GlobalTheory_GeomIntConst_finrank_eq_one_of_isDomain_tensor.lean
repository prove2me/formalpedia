-- Prove2me | Theorems.hex_5c.hex_73.Thm_GlobalTheory_GeomIntConst_finrank_eq_one_of_isDomain_tensor
-- name    : GlobalTheory.GeomIntConst.finrank_eq_one_of_isDomain_tensor
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T12:53:06.38492+00:00
-- url     : https://prove2.me/theorems/5c735920-6564-5c19-b694-0d7a94570ae3
-- title:
--   Geom Int Const: finrank eq one of is Domain tensor
-- statement:
--   The Geom Int Const construction uses the finrank eq one of is Domain tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GeometricallyIntegralAlgebraicConstantsMemRange.lean#L13-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GeometricallyIntegralAlgebraicConstantsMemRange.lean#L13-L34

import Mathlib
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_92.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModificationLineBundleGlobalSectionsDimPullEq
import Definitions.hex_74.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeometricallyIntegralAlgebraicConstantsMemRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open scoped TensorProduct
open GlobalTheory GlobalTheory.GeomIntConst

theorem GlobalTheory.GeomIntConst.finrank_eq_one_of_isDomain_tensor {F L : Type} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsDomain (L ⊗[F] L)] : Module.finrank F L = 1 := by sorry
