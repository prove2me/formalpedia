-- Prove2me | Theorems.hex_70.hex_fb.Thm_GlobalTheory_DiagUnip_incV_mulVec
-- name    : GlobalTheory.DiagUnip.incV_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:05:45.64098+00:00
-- url     : https://prove2.me/theorems/70fbd091-0bad-58bf-8d89-7802c98d1e24
-- title:
--   Diag Unip: inc V mul Vec
-- statement:
--   The Diag Unip construction uses the inc V mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairRestrictionIsPair.lean#L87-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairRestrictionIsPair.lean#L87-L89

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_4d.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipMat
import Definitions.hex_8a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusMulVecX
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairRestrictionIsPair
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
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.DiagUnip
open Matrix

theorem GlobalTheory.DiagUnip.incV_mulVec {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {k l : ℕ} (A : Matrix (Fin k) (Fin l) E)
    (u : Fin l → E) : incV F (A *ᵥ u) = incM F A *ᵥ incV F u := by sorry
