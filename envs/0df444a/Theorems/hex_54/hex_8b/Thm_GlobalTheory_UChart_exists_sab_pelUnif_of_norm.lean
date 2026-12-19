-- Prove2me | Theorems.hex_54.hex_8b.Thm_GlobalTheory_UChart_exists_sab_pelUnif_of_norm
-- name    : GlobalTheory.UChart.exists_sab_pelUnif_of_norm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T04:54:38.356627+00:00
-- url     : https://prove2.me/theorems/548b9060-13f9-5b27-9f5f-d3c0a5e86b35
-- title:
--   UChart: exists sab pel Unif of norm
-- statement:
--   The UChart construction uses the exists sab pel Unif of norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSemiAbelianPelUniformisationOfNorm.lean#L28-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSemiAbelianPelUniformisationOfNorm.lean#L28-L48

import Mathlib
import Definitions.hex_65.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_USt
import Definitions.hex_99.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSemiAbelianUniformisationCompleteNormalBaseStatement
import Definitions.hex_c8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingActionExtensionToUniformisedSemiAbeliaStatement
import Definitions.hex_f9.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationRingActionAdjointCubeBundle
import Definitions.hex_fa.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundlePrimitiveOfEvenNormDataStatement
import Definitions.hex_cd.hex_12.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsSymmetricOfSymmetryGenerator
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_87.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemiAbelianPelUniformisationOfNorm
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.UChart

theorem GlobalTheory.UChart.exists_sab_pelUnif_of_norm {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (R : Type)
    [CommRing R] [IsDomain R] [IsLocalRing R] (hR : Base R) (D : DegData R (maximalIdeal R))
    [inst : Module (𝓞 E) D.toPre.X] (oD : letI := H.starRing; D.toPre.OAct (𝓞 E))
    (hw : letI := H.starRing; TraceFormTwistIso D.toPre oD H.w0) :
    ∃ (t : SAB H (Sp R)) (P : PELUnif (maximalIdeal R) t), P.D = D ∧ HEq P.mod inst ∧ HEq P.oD oD := by sorry
