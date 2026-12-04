-- Prove2me | Theorems.hex_84.hex_28.Thm_P2M_GlobalTheory_HeckeBorelChange_scal_mul___10b1470988f9
-- name    : P2M_GlobalTheory_HeckeBorelChange_scal_mul___10b1470988f9
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:59:04.92495+00:00
-- url     : https://prove2.me/theorems/8428342f-b13a-568a-b036-fa19cbca340a
-- title:
--   P2 M Global Theory Hecke Borel Change scal mul   10b1470988f9: P2 M Global Theory Hecke Borel Change scal mul   10b1470988f9
-- statement:
--   The P2 M Global Theory Hecke Borel Change scal mul   10b1470988f9 construction uses the P2 M Global Theory Hecke Borel Change scal mul   10b1470988f9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HeckeQuotientFrameChangeOfTriangularFrameChange.lean#L52-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HeckeQuotientFrameChangeOfTriangularFrameChange.lean#L52-L54

import Mathlib
import Definitions.hex_aa.hex_d7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckeValueIntegrality
import Definitions.hex_b2.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckePointLawsOfTransport
import Definitions.hex_19.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LowerTriIsUnitDet
import Definitions.hex_f4.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueFrameChangeByMatrices
import Definitions.hex_c2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsCombAtGMulVec
import Definitions.hex_b4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FibreSectionGeneratesOfNowhereZero
import Definitions.hex_9d.hex_24.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProofFree
import Definitions.hex_56.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeQuotientFrameChangeOfTriangularFrameChange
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori GlobalTheory.HeckeFrCompare GlobalTheory.HeckePointLaw
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HeckeBorelChange
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l}

theorem P2M_GlobalTheory_HeckeBorelChange_scal_mul___10b1470988f9 {S : Type} [CommRing S] (x : Sp S ⟶ Xo.X) (a b : S) (i : (PPx x).ι) :
    scal x (a * b) i = scal x a i * scal x b i := by sorry

alias «GlobalTheory».«HeckeBorelChange».«scal_mul''» := P2M_GlobalTheory_HeckeBorelChange_scal_mul___10b1470988f9
