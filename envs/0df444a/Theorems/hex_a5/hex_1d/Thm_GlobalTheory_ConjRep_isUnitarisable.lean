-- Prove2me | Theorems.hex_a5.hex_1d.Thm_GlobalTheory_ConjRep_isUnitarisable
-- name    : GlobalTheory.ConjRep.isUnitarisable
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:05:52.67329+00:00
-- url     : https://prove2.me/theorems/a51dceb3-d54d-5bf8-8fce-279747ce2b1b
-- title:
--   Conj Rep: is Unitarisable
-- statement:
--   The Conj Rep construction uses the is Unitarisable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SemilinearEquivPreservesProperties.lean#L59-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SemilinearEquivPreservesProperties.lean#L59-L72

import Mathlib
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_6c.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SemilinearEquivPreservesProperties
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.PRep GlobalTheory.AdelicU GlobalTheory.LFun
open GlobalTheory GlobalTheory.ConjRep
variable {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ G V} {ρ' : Representation ℂ G W}

theorem GlobalTheory.ConjRep.isUnitarisable (e : V ≃ₛₗ[starRingEnd ℂ] W) (he : ∀ g x, e (ρ g x) = ρ' g (e x))
    (h : GlobalTheory.LGrp.IsUnitarisable ρ) : GlobalTheory.LGrp.IsUnitarisable ρ' := by sorry
