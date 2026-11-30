-- Prove2me | Theorems.hex_64.hex_72.Thm_Formalism_IndefR_Fin_val_emb_le
-- name    : Formalism.IndefR.Fin.val_emb_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:56:05.660052+00:00
-- url     : https://prove2.me/theorems/6472f4c0-4392-54c6-aadd-7253c8edd10b
-- title:
--   Fin: val emb le
-- statement:
--   The Fin construction uses the val emb le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/IdemElt.lean#L219-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/IdemElt.lean#L219-L227

import Definitions.hex_f2.hex_e0.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemLoc
import Definitions.hex_70.hex_13.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemElt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Polynomial
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (v : HeightOneSpectrum (𝓞 D.host.F))

theorem Formalism.IndefR.Fin.val_emb_le (ι : D.host.E →ₐ[D.host.F] v.adicCompletion D.host.F) (x : 𝓞 D.host.E) :
    Valued.v (ι (x : D.host.E)) ≤ 1 := by sorry
