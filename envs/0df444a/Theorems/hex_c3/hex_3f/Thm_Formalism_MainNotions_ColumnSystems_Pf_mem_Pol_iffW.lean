-- Prove2me | Theorems.hex_c3.hex_3f.Thm_Formalism_MainNotions_ColumnSystems_Pf_mem_Pol_iffW
-- name    : Formalism.MainNotions.ColumnSystems.Pf.mem_Pol_iffW
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T06:43:28.328851+00:00
-- url     : https://prove2.me/theorems/c33f742f-4c61-5cac-ba2a-d447d5fb8e58
-- title:
--   Pf: mem Pol iff W
-- statement:
--   The Pf construction uses the mem Pol iff W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/YcondFactor.lean#L64-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/YcondFactor.lean#L64-L72

import Definitions.hex_3e.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TCoreDef
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_7c.hex_74.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_YcondFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable {X : Loc} {O : Type} [CommRing O] [IsDomain O]

theorem Formalism.MainNotions.ColumnSystems.Pf.mem_Pol_iffW {d : X.TT × Bool → ℕ} {P : RHH O X} :
    P ∈ Pol (KK O) (ι := X.TT × Bool) (X.m + 1) d ↔ ∀ l, HomW (mdHom X l) (d l) P := by sorry
