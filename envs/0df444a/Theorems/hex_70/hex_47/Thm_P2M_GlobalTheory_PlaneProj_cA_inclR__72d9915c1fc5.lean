-- Prove2me | Theorems.hex_70.hex_47.Thm_P2M_GlobalTheory_PlaneProj_cA_inclR__72d9915c1fc5
-- name    : P2M_GlobalTheory_PlaneProj_cA_inclR__72d9915c1fc5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:18:15.64951+00:00
-- url     : https://prove2.me/theorems/704751cd-bc4c-5e64-bde1-ce930d7efb64
-- title:
--   P2 M Global Theory Plane Proj c A incl R  72d9915c1fc5: P2 M Global Theory Plane Proj c A incl R  72d9915c1fc5
-- statement:
--   The P2 M Global Theory Plane Proj c A incl R  72d9915c1fc5 construction uses the P2 M Global Theory Plane Proj c A incl R  72d9915c1fc5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentStabilizerLeviDecomposition.lean#L93-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentStabilizerLeviDecomposition.lean#L93-L95

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a4.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameDualGram
import Definitions.hex_39.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentStabilizerLeviDecomposition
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.PlaneProj
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_PlaneProj_cA_inclR__72d9915c1fc5 (σ : E →ₐ[F] E) (a : E) : cA σ (inclR (F := F) (AF F) a) = inclR (F := F) (AF F) (σ a) := by sorry

alias «GlobalTheory».«PlaneProj».«cA_inclR'» := P2M_GlobalTheory_PlaneProj_cA_inclR__72d9915c1fc5
