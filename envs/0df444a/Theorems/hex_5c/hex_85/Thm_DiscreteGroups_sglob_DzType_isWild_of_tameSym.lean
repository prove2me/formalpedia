-- Prove2me | Theorems.hex_5c.hex_85.Thm_DiscreteGroups_sglob_DzType_isWild_of_tameSym
-- name    : DiscreteGroups.sglob.DzType.isWild_of_tameSym
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:53:46.15777+00:00
-- url     : https://prove2.me/theorems/5c85c3e2-f534-5159-b0c0-b12177bc0ee4
-- title:
--   Dz Type: is Wild of tame Sym
-- statement:
--   The Dz Type construction uses the is Wild of tame Sym property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzTame.lean#L109-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzTame.lean#L109-L121

import Mathlib
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_14.hex_d8.Def_Development_DiscreteGroups_GlobalIrreducibility_DzTame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne
set_option linter.all false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] {A : ValuationSubring Ω}

theorem DiscreteGroups.sglob.DzType.isWild_of_tameSym {σ : Ine (F := E) A} (h : ∀ (x : Ω) (hx : x ≠ 0), tameSym hx σ = 1) :
    Formalism.MainNotions.BlochKatoReduction.IsWild A (σ : G E Ω) := by sorry
