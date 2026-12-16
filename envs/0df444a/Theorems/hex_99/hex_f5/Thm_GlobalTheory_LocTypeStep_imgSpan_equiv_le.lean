-- Prove2me | Theorems.hex_99.hex_f5.Thm_GlobalTheory_LocTypeStep_imgSpan_equiv_le
-- name    : GlobalTheory.LocTypeStep.imgSpan_equiv_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:44:37.69357+00:00
-- url     : https://prove2.me/theorems/99f57672-aa90-5262-a059-6635fc11e4b4
-- title:
--   Loc Type Step: img Span equiv le
-- statement:
--   The Loc Type Step construction uses the img Span equiv le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeHyperbolicPlaneResidue.lean#L43-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeHyperbolicPlaneResidue.lean#L43-L49

import Mathlib
import Definitions.hex_74.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLocType
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBThetaDescentIdentity
import Definitions.hex_81.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlCastRfl
import Definitions.hex_38.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegralBis
import Definitions.hex_5c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianPlaneUnipotentIdentityStatement
import Definitions.hex_59.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviCharacterCuspIntegralStatement
import Definitions.hex_2a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneGramRestrictionStatement
import Definitions.hex_e4.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantInducedRepEquivProductStatement
import Definitions.hex_d8.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentationRestrictionIntertwinerExistsStatement
import Definitions.hex_6c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedCharacterCompositionSeries
import Definitions.hex_d6.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeHyperbolicPlaneResidue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.LocTypeGood
noncomputable section
open GlobalTheory GlobalTheory.LocTypeStep
variable {G V V' X : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] [AddCommGroup X]
  [Module ℂ X]

theorem GlobalTheory.LocTypeStep.imgSpan_equiv_le {I : Representation ℂ G V} {I' : Representation ℂ G V'} (φ : I.Equiv I')
    (ρ : Representation ℂ G X) : imgSpan I' ρ ≤ imgSpan I ρ := by sorry
