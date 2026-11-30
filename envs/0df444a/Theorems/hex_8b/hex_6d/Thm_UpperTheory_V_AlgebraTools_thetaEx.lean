-- Prove2me | Theorems.hex_8b.hex_6d.Thm_UpperTheory_V_AlgebraTools_thetaEx
-- name    : UpperTheory.V.AlgebraTools.thetaEx
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:17:09.281405+00:00
-- url     : https://prove2.me/theorems/8b6df2a0-b638-50ab-a9fd-b49de4bae563
-- title:
--   Algebra Tools: theta Ex
-- statement:
--   The Algebra Tools construction uses the theta Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/IwThetaEx.lean#L33-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/IwThetaEx.lean#L33-L50

import Definitions.hex_5a.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HeckePairTop
import Definitions.hex_4e.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwMonoidExt
import Definitions.hex_cf.hex_69.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwDomMul
import Definitions.hex_45.hex_7b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwThetaEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools

theorem UpperTheory.V.AlgebraTools.thetaEx :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (C : Subgroup 𝓀[k]ˣ) (A M : Type) [CommRing A] [AddCommGroup M] [Module A M] (ρ : Representation A (GL (Fin n) k) M), IsUnit (resCard k : A) → ∃! θ : (Fin n → kˣ) →* (Module.End A (fixd ρ (iwC k n C)))ˣ, ∀ t, Dom t → (θ t : Module.End A (fixd ρ (iwC k n C))) = hk ρ (iwC k n C) (diagT k (Fin n) t) := by sorry
