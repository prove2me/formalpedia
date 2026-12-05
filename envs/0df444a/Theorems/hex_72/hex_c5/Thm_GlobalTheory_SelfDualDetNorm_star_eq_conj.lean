-- Prove2me | Theorems.hex_72.hex_c5.Thm_GlobalTheory_SelfDualDetNorm_star_eq_conj
-- name    : GlobalTheory.SelfDualDetNorm.star_eq_conj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:51:13.748571+00:00
-- url     : https://prove2.me/theorems/72c516b5-929a-588d-a5e7-4f6cfd0fb218
-- title:
--   Self Dual Det Norm: star eq conj
-- statement:
--   The Self Dual Det Norm construction uses the star eq conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelDetIdealSelfDualNormOne.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelDetIdealSelfDualNormOne.lean#L11-L17

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_3a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelDetIdealSelfDualNormOne
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker
open GlobalTheory GlobalTheory.SelfDualDetNorm

theorem GlobalTheory.SelfDualDetNorm.star_eq_conj (D : D7) (x : D.host.E) :
    (letI := D.host.cmStar; star x) = D.host.conj x := by sorry
