-- Prove2me | Theorems.hex_ad.hex_52.Thm_P2M_GlobalTheory_IntEigTransport_isTan_iff_isTangent__1685841ab8c0
-- name    : P2M_GlobalTheory_IntEigTransport_isTan_iff_isTangent__1685841ab8c0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T18:25:45.409297+00:00
-- url     : https://prove2.me/theorems/ad529073-0842-5bb1-975f-8dac67e4a08f
-- title:
--   P2 M Global Theory Int Eig Transport is Tan iff is Tangent  1685841ab8c0: P2 M Global Theory Int Eig Transport is Tan iff is Tangent  1685841ab8c0
-- statement:
--   The P2 M Global Theory Int Eig Transport is Tan iff is Tangent  1685841ab8c0 construction uses the P2 M Global Theory Int Eig Transport is Tan iff is Tangent  1685841ab8c0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralEigenBasisTransportPullbackDvr.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralEigenBasisTransportPullbackDvr.lean#L20-L27

import Mathlib
import Definitions.hex_34.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadsZero
import Definitions.hex_d4.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundaryExtensionIndependentOfModel
import Definitions.hex_1a.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FlatSectionAndDegree
import Definitions.hex_17.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeterminantSectionRule
import Definitions.hex_42.hex_21.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_PremisesOfProper
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_76.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralEigenBasisTransportPullbackDvr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AllWt GlobalTheory.BdryUnit
open AlgebraicGeometry CategoryTheory Limits
set_option autoImplicit false
noncomputable section
open MonObj MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.IntEigTransport

theorem P2M_GlobalTheory_IntEigTransport_isTan_iff_isTangent__1685841ab8c0 {V : Type} [CommRing V] {G : Over (Sp V)} [GrpObj G] (w : epsR V ⟶ G) :
    IsTan (V := V) (R := V) (G := G) w ↔ IsTangent w := by sorry

alias «GlobalTheory».«IntEigTransport».«isTan_iff_isTangent'» := P2M_GlobalTheory_IntEigTransport_isTan_iff_isTangent__1685841ab8c0
