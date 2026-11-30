-- Prove2me | Theorems.hex_95.hex_9a.Thm_P2M_GlobalTheory_CharDepth_EigExt___injective_363409622df9
-- name    : P2M_GlobalTheory_CharDepth_EigExt___injective_363409622df9
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:12:46.834631+00:00
-- url     : https://prove2.me/theorems/959a9090-0523-59cd-bedc-2a6f02883108
-- title:
--   P2 M Global Theory Char Depth Eig Ext   injective 363409622df9: P2 M Global Theory Char Depth Eig Ext   injective 363409622df9
-- statement:
--   The P2 M Global Theory Char Depth Eig Ext   injective 363409622df9 construction uses the P2 M Global Theory Char Depth Eig Ext   injective 363409622df9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CmTypeDirectionsEigenbasisValuedIntegers.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CmTypeDirectionsEigenbasisValuedIntegers.lean#L39-L43

import Mathlib
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_0f.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_BiextCoeffSecondLinear
import Definitions.hex_28.hex_20.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_SaturationChartsHolds
import Definitions.hex_f0.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCmTypeEmbeddingsIntoValuationRingStatement
import Definitions.hex_d6.hex_00.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartDirectionsIsEigenBasisStatement
import Definitions.hex_25.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsEigenBasisMapFlatBaseChangeStatement
import Definitions.hex_68.hex_db.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmTypeDirectionsEigenbasisValuedIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
open GlobalTheory.CharDepth TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CharDepth GlobalTheory.CharDepth.EigExt

theorem P2M_GlobalTheory_CharDepth_EigExt___injective_363409622df9 {T : CDVR} {p : ℕ} [Fact p.Prime] (X : ValExt T p) : Function.Injective X.ι := by sorry

alias «GlobalTheory».«CharDepth».«EigExt».«ι_injective» := P2M_GlobalTheory_CharDepth_EigExt___injective_363409622df9
