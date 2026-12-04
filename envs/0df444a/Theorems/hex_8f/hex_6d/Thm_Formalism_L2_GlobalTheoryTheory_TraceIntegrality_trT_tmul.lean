-- Prove2me | Theorems.hex_8f.hex_6d.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_trT_tmul
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.trT_tmul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:33:13.793155+00:00
-- url     : https://prove2.me/theorems/8f6dc5e3-6d1c-54b1-92ef-6e36176b1d94
-- title:
--   Trace Integrality: tr T tmul
-- statement:
--   The Trace Integrality construction uses the tr T tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PClsTieLoc.lean#L104-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PClsTieLoc.lean#L104-L106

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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.trT_tmul {F E R : Type} [Field F] [Field E] [Algebra F E] [CommRing R] [Algebra F R] (a : E) (r : R) :
    trT F E R (a ⊗ₜ r) = algebraMap F R (Algebra.trace F E a) * r := by sorry
