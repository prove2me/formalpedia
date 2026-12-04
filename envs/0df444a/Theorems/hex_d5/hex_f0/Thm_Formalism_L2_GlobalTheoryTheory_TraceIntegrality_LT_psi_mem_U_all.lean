-- Prove2me | Theorems.hex_d5.hex_f0.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_LT_psi_mem_U_all
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT.psi_mem_U_all
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:26:02.252876+00:00
-- url     : https://prove2.me/theorems/d5f067c9-39a2-5dd9-9b40-008060ba3c8b
-- title:
--   LT: psi mem U all
-- statement:
--   The LT construction uses the psi mem U all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PLemTMain.lean#L14-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PLemTMain.lean#L14-L52

import Definitions.hex_0e.hex_42.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTSpan
import Definitions.hex_12.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTMain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Module
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT.psi_mem_U_all (S : HSpace E) (M : Model S) (L : Submodule (𝓞 E) S.V) {ι : Type} [Fintype ι] [DecidableEq ι]
    (e : Basis ι ℤ L) (hL : Submodule.IsLattice E L) (v : S.V) : psi M v ∈ UU M L e := by sorry
