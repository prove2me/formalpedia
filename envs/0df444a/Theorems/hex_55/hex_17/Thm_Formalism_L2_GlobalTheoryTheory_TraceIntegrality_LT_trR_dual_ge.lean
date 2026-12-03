-- Prove2me | Theorems.hex_55.hex_17.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_LT_trR_dual_ge
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT.trR_dual_ge
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T05:12:42.900867+00:00
-- url     : https://prove2.me/theorems/5517be47-828a-5afb-b353-9a647c3e487a
-- title:
--   LT: tr R dual ge
-- statement:
--   The LT construction uses the tr R dual ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PLemTLat.lean#L46-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PLemTLat.lean#L46-L65

import Definitions.hex_7f.hex_63.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTEmb
import Definitions.hex_f9.hex_b5.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTNorm
import Definitions.hex_4d.hex_95.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTGeo
import Definitions.hex_c5.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTLat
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
variable (S : HSpace E) (hσ : ∀ (φ : E →+* ℂ) a, φ (star a) = star (φ a)) (hsig : S.SigOK) (hpos : S.IsPosDef)
include hσ hsig hpos

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT.trR_dual_ge (q : ℕ) (hq : q ≠ 0) (L : Submodule (𝓞 E) S.V) (hL : LatT S q L) (z : S.V) (hz : TrDual S L z)
    (hz0 : z ≠ 0) :
    (finrank ℚ E : ℝ) * ((q : ℝ) * ((discr E).natAbs : ℝ) ^ 2) ^ (-(1 / (finrank ℚ E : ℝ))) ≤ trR (S.hT z z) := by sorry
