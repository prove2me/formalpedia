-- Prove2me | Theorems.hex_9d.hex_99.Thm_P2M_GlobalTheory_KSFam_conj_embK__4c6253ebe7d0
-- name    : P2M_GlobalTheory_KSFam_conj_embK__4c6253ebe7d0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T05:45:29.229319+00:00
-- url     : https://prove2.me/theorems/9d992335-434d-5cc9-a5b3-25c28d4e48b0
-- title:
--   P2 M Global Theory KSFam conj emb K  4c6253ebe7d0: P2 M Global Theory KSFam conj emb K  4c6253ebe7d0
-- statement:
--   The P2 M Global Theory KSFam conj emb K  4c6253ebe7d0 construction uses the P2 M Global Theory KSFam conj emb K  4c6253ebe7d0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsKodairaSpencerMatrixFirstOrderDeformation.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsKodairaSpencerMatrixFirstOrderDeformation.lean#L31-L36

import Definitions.hex_20.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKSIffKsRel
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_51.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvRFrMapOfIsReduced
import Definitions.hex_f3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeSpectrumDualNumberEq
import Definitions.hex_1a.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKSRIffIsKS
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_27.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingActionOfIsGrpPullback
import Definitions.hex_2e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKodairaSpencerValueEndomorphismLiftStatement
import Definitions.hex_ef.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarizationFormIsotropicFiltrationStatement
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationFormAdjointCmActionModuliPointStatement
import Definitions.hex_be.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerUniqueValueAbelianSchemeCommRingStatement
import Definitions.hex_31.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTangentFrameOfFramedPointCommRingStatement
import Definitions.hex_49.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpPullbackBasisLiftCompatibleStatement
import Definitions.hex_b7.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerRowDualEigenvectorMemSpanRingStatement
import Definitions.hex_16.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKodairaSpencerMatrixFirstOrderDeformation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS GlobalTheory.TangentOrigin
open GlobalTheory.FlagMod GlobalTheory.TopForm
open GlobalTheory.FlagTan (dimFlag psiSet TIx HIx VIx IsTanFrame IsDef IsVert KSIso kap)
open GlobalTheory.AllWt (exOf)
open scoped Classical
open GlobalTheory.DeRham GlobalTheory.Cris
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.KSFam

theorem P2M_GlobalTheory_KSFam_conj_embK__4c6253ebe7d0 {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {l : Level H} (c : Coeff l)
    (τ : E →+* ℂ) (z : 𝓞 E) : embK c (conjEmb τ) (H.bar z) = embK c τ z := by sorry

alias «GlobalTheory».«KSFam».«conj_embK'» := P2M_GlobalTheory_KSFam_conj_embK__4c6253ebe7d0
