-- Prove2me | Theorems.hex_bc.hex_71.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_mem_intOE_of_inclE
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.mem_intOE_of_inclE
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:36:31.279074+00:00
-- url     : https://prove2.me/theorems/bc71e079-0a31-57a6-b2de-998d5df3b2b9
-- title:
--   Trace Integrality: mem int OE of incl E
-- statement:
--   The Trace Integrality construction uses the mem int OE of incl E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PClsTieLoc.lean#L108-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PClsTieLoc.lean#L108-L158

import Definitions.hex_c0.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_Statement
import Definitions.hex_2c.hex_aa.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieLoc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.UG IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.mem_intOE_of_inclE (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [IsScalarTower ℚ F E] (x : E)
    (hx : inclE (F := F) (FiniteAdeleRing (𝓞 F) F) x ∈ tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)) :
    x ∈ (algebraMap (𝓞 E) E).range := by sorry
