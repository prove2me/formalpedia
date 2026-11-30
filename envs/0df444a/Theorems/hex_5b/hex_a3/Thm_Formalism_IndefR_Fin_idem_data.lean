-- Prove2me | Theorems.hex_5b.hex_a3.Thm_Formalism_IndefR_Fin_idem_data
-- name    : Formalism.IndefR.Fin.idem_data
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:12:30.956048+00:00
-- url     : https://prove2.me/theorems/5ba3375a-b4b1-4c55-9b29-b1a7c234e634
-- title:
--   Fin: idem data
-- statement:
--   The Fin construction uses the idem data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/FinPartPhiE.lean#L67-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/FinPartPhiE.lean#L67-L295

import Definitions.hex_70.hex_13.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemElt
import Definitions.hex_0c.hex_4c.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FinPartPhiE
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
set_option maxHeartbeats 1000000

theorem Formalism.IndefR.Fin.idem_data (P : HeightOneSpectrum (𝓞 D.host.E)) (hP : ¬ Lev.IsConjPl (D := D) P P)
    (v : HeightOneSpectrum (𝓞 D.host.F))
    (hv : P.asIdeal.comap (algebraMap (𝓞 D.host.F) (𝓞 D.host.E)) = v.asIdeal) :
    ∃ (e : AE D) (ι : D.host.E →ₐ[D.host.F] v.adicCompletion D.host.F), Formalism.L2.NTheta.IsIdemAt e P ∧
      IsPlaceIdem D v (sA v 1) ∧ e + cA D e = phiE v 1 ∧
      (∀ z : AE D, z * e = e * phiE v (compV v ι (finPart D z))) ∧ compV v ι (finPart D e) = 1 := by sorry
