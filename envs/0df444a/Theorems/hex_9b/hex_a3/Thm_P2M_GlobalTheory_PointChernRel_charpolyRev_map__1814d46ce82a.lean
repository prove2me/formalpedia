-- Prove2me | Theorems.hex_9b.hex_a3.Thm_P2M_GlobalTheory_PointChernRel_charpolyRev_map__1814d46ce82a
-- name    : P2M_GlobalTheory_PointChernRel_charpolyRev_map__1814d46ce82a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:42:10.967776+00:00
-- url     : https://prove2.me/theorems/9ba3c953-bbe7-5288-8900-1fa01262032f
-- title:
--   P2 M Global Theory Point Chern Rel charpoly Rev map  1814d46ce82a: P2 M Global Theory Point Chern Rel charpoly Rev map  1814d46ce82a
-- statement:
--   The P2 M Global Theory Point Chern Rel charpoly Rev map  1814d46ce82a construction uses the P2 M Global Theory Point Chern Rel charpoly Rev map  1814d46ce82a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernPolyTopDensityGrassmannRelationOriginZero.lean#L61-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernPolyTopDensityGrassmannRelationOriginZero.lean#L61-L66

import Mathlib
import Definitions.hex_e0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultOfNotMem
import Definitions.hex_01.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VecMulVecComm
import Definitions.hex_5e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopDegreeFormCoeffEqTensorSquareTopCoefficientStatement
import Definitions.hex_ec.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TracePowGrassmannBlockCurvatureSupertraceZeroStatement
import Definitions.hex_d3.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharpolyRevMulCharpolyRevEqOneOfTracePowAddEqZerStatement
import Definitions.hex_6d.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernCurvatureInvOneSubConjMulTransposeAtZeroStatement
import Definitions.hex_2d.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernPolyTopDensityGrassmannRelationOriginZero
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Classical
open scoped Matrix
open GlobalTheory GlobalTheory.PointChernRel
open GlobalTheory.GoodMetric GlobalTheory.HermFrame GlobalTheory.PointChern GlobalTheory.GrassModel MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo.Tor NumberField

theorem P2M_GlobalTheory_PointChernRel_charpolyRev_map__1814d46ce82a {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {m : ℕ} (M : Matrix (Fin m) (Fin m) R) :
    M.charpolyRev.map f = (M.map f).charpolyRev := by sorry

alias «GlobalTheory».«PointChernRel».«charpolyRev_map'» := P2M_GlobalTheory_PointChernRel_charpolyRev_map__1814d46ce82a
