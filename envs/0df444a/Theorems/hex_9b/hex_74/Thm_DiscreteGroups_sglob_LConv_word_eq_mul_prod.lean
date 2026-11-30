-- Prove2me | Theorems.hex_9b.hex_74.Thm_DiscreteGroups_sglob_LConv_word_eq_mul_prod
-- name    : DiscreteGroups.sglob.LConv.word_eq_mul_prod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:23:07.118015+00:00
-- url     : https://prove2.me/theorems/9b7450f4-2f2b-4ec7-8a95-fdebe283a30c
-- title:
--   LConv: word eq mul prod
-- statement:
--   The LConv construction uses the word eq mul prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvDens.lean#L43-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvDens.lean#L43-L48

import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_b4.hex_d3.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_FinOfPI
import Definitions.hex_34.hex_5c.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvDens
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv
open CompanionTheory.D.gk.admitted

theorem DiscreteGroups.sglob.LConv.word_eq_mul_prod {R : Type*} [Ring R] (e : R) (he : e * e = e) (l : List R) :
    word e l = e * (l.map fun a => e * a * e).prod := by sorry
