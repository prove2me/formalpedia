-- Prove2me | Theorems.hex_d8.hex_dd.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Cc_gramFac_of_definite
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc.gramFac_of_definite
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:18:07.569457+00:00
-- url     : https://prove2.me/theorems/d8ddb22c-1cdc-5943-a528-e5eb4fdace3c
-- title:
--   Cc: gram Fac of definite
-- statement:
--   The Cc construction uses the gram Fac of definite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PCoordH.lean#L37-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PCoordH.lean#L37-L44

import Definitions.hex_7a.hex_a1.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoordQ
import Definitions.hex_c1.hex_36.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoordH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open scoped ComplexOrder
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc
variable {E : Type} [Field E] [NumberField E] [StarRing E]
open Formalism.BasicNotions

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc.gramFac_of_definite (S : HSpace E) (hstar : ∀ (φ : E →+* ℂ) a, φ (star a) = star (φ a))
    (hsig : S.SigOK) (hdef : S.IsDefinite) : GramFac S := by sorry
