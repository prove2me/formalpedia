-- Prove2me | Theorems.hex_a3.hex_fd.Thm_P2M_GlobalTheory_ThK_EvAt0_ZPartArc_piInf_inclR__7602af66b796
-- name    : P2M_GlobalTheory_ThK_EvAt0_ZPartArc_piInf_inclR__7602af66b796
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:58:29.363914+00:00
-- url     : https://prove2.me/theorems/a3fd1d4b-fc46-539e-a35e-9e370243a308
-- title:
--   P2 M Global Theory Th K Ev At0 ZPart Arc pi Inf incl R  7602af66b796: P2 M Global Theory Th K Ev At0 ZPart Arc pi Inf incl R  7602af66b796
-- statement:
--   The P2 M Global Theory Th K Ev At0 ZPart Arc pi Inf incl R  7602af66b796 construction uses the P2 M Global Theory Th K Ev At0 ZPart Arc pi Inf incl R  7602af66b796 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagrangianEvaluationTranslation.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagrangianEvaluationTranslation.lean#L19-L20

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_38.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormLeIncInf
import Definitions.hex_4b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinHasTemperateGrowth
import Definitions.hex_b2.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneModelRestrictionCompatible
import Definitions.hex_3b.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianEvaluationTranslation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.ThK.EvAt0
open GlobalTheory.ThK.EvAt0.PolD
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.EvAt0 GlobalTheory.ThK.EvAt0.ZPartArc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_ThK_EvAt0_ZPartArc_piInf_inclR__7602af66b796 {w : InfinitePlace F} (τ : EmbOver E w) (x : E) : piInf τ (inclR (F := F) (AF F) x) = τ.1 x := by sorry

alias «GlobalTheory».«ThK».«EvAt0».«ZPartArc».«piInf_inclR'» := P2M_GlobalTheory_ThK_EvAt0_ZPartArc_piInf_inclR__7602af66b796
