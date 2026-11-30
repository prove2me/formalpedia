-- Prove2me | Theorems.hex_5e.hex_1b.Thm_Formalism_IndefR_Fin_compV_incA
-- name    : Formalism.IndefR.Fin.compV_incA
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:41:54.209531+00:00
-- url     : https://prove2.me/theorems/5e1b69f4-7de8-42b4-b364-323303abfd07
-- title:
--   Fin: comp V inc A
-- statement:
--   The Fin construction uses the comp V inc A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/IdemElt.lean#L214-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/IdemElt.lean#L214-L217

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

theorem Formalism.IndefR.Fin.compV_incA (ι : D.host.E →ₐ[D.host.F] v.adicCompletion D.host.F) (w : D.host.E) :
    compV v ι (finPart D (incA D w)) = ι w := by sorry
