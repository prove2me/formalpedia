-- Prove2me | Theorems.hex_8e.hex_72.Thm_Formalism_IndefR_Fin_split_datum
-- name    : Formalism.IndefR.Fin.split_datum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:35:44.326944+00:00
-- url     : https://prove2.me/theorems/8e72b119-af52-5eb7-bb50-309b30093a0c
-- title:
--   Fin: split datum
-- statement:
--   The Fin construction uses the split datum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/IdemElt.lean#L46-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/IdemElt.lean#L46-L72

import Definitions.hex_f2.hex_e0.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemLoc
import Definitions.hex_70.hex_13.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemElt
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Polynomial
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.Fin.split_datum (P : HeightOneSpectrum (𝓞 D.host.E)) (hP : ¬ Lev.IsConjPl (D := D) P P)
    (v : HeightOneSpectrum (𝓞 D.host.F)) (hv : P.asIdeal.comap (algebraMap (𝓞 D.host.F) (𝓞 D.host.E)) = v.asIdeal) :
    ∃ (b : 𝓞 D.host.E) (t N : 𝓞 D.host.F), b ∈ P.asIdeal ∧ starO b ∉ P.asIdeal ∧
      algebraMap D.host.F D.host.E (t : D.host.F) = (b : D.host.E) + star (b : D.host.E) ∧
      algebraMap D.host.F D.host.E (N : D.host.F) = (b : D.host.E) * star (b : D.host.E) ∧
      t ∉ v.asIdeal ∧ N ∈ v.asIdeal := by sorry
