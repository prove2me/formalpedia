-- Prove2me | Theorems.hex_6a.hex_5d.Thm_Formalism_L2_Col_DecoSet_inertSet_symm
-- name    : Formalism.L2.Col.DecoSet.inertSet_symm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T07:01:27.909972+00:00
-- url     : https://prove2.me/theorems/6a5debb2-4609-5e36-a4b3-0f9a6e583956
-- title:
--   Deco Set: inert Set symm
-- statement:
--   The Deco Set construction uses the inert Set symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeInert.lean#L68-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeInert.lean#L68-L69

import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_72.hex_ce.Def_Formalism_LocalToGlobal_Columns_HeckeInert
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
variable {ST SG : Finset (HeightOneSpectrum (𝓞 E))}

theorem Formalism.L2.Col.DecoSet.inertSet_symm {P : Ideal (𝓞 E)} {s : List ℕ} {d e : DecoSet E n ST SG} :
    e ∈ d.inertSet P s ↔ d ∈ e.inertSet P s := by sorry
