-- Prove2me | Theorems.hex_d1.hex_6f.Thm_GlobalTheory_EqCharCusp_exists_goodAt
-- name    : GlobalTheory.EqCharCusp.exists_goodAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:02:48.448944+00:00
-- url     : https://prove2.me/theorems/d16ffcc7-5cdb-5efa-af2c-3f626f2bc28d
-- title:
--   Eq Char Cusp: exists good At
-- statement:
--   The Eq Char Cusp construction uses the exists good At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CuspFormIntegralValuesEqualCharacteristic.lean#L21-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CuspFormIntegralValuesEqualCharacteristic.lean#L21-L29

import Mathlib
import Definitions.hex_37.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BddGood
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_f0.hex_88.Def_Formalism_LocalToGlobal_ProjectiveLattices_MulCMemSec
import Definitions.hex_e9.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspFormBoundGoodPointsExtendsAllPoints
import Definitions.hex_e5.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupSetFinitelyGenerated
import Definitions.hex_5f.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SubsingletonOfScalar
import Definitions.hex_76.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SectionIntegralEqualCharAbelianLocusStatement
import Definitions.hex_dd.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspFormIntegralArcSectionEqualCharStatement
import Definitions.hex_93.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsComplexEmbeddingFractionFieldFiniteOverCdvStatement
import Definitions.hex_3c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspFormIntegralValuesEqualCharacteristic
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
open GlobalTheory GlobalTheory.EqCharCusp
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.GoodPts GlobalTheory.GoodTransfer

theorem GlobalTheory.EqCharCusp.exists_goodAt {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (l : Level H) :
    ∃ p : ℕ, p.Prime ∧ l.GoodAt p := by sorry
