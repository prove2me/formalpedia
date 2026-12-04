-- Prove2me | Theorems.hex_6d.hex_e9.Thm_Formalism_IndefR_Fin_VacEx_phi_heis_half
-- name    : Formalism.IndefR.Fin.VacEx.phi_heis_half
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:14:57.85876+00:00
-- url     : https://prove2.me/theorems/6de9cc33-1cb6-53fa-858b-d289542e089f
-- title:
--   Vac Ex: phi heis half
-- statement:
--   The Vac Ex construction uses the phi heis half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/VacExA.lean#L415-L455
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/VacExA.lean#L415-L455

import Definitions.hex_4d.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TwoSplitIdem
import Definitions.hex_70.hex_13.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemElt
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_82.hex_db.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_VacExA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 400000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.VacEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (S T : HSp D)
variable {S T}

theorem Formalism.IndefR.Fin.VacEx.phi_heis_half (hdy : DyadIdem D) (ψ : AddChar (AF D.host.F) ℂ) {Λ : AddSubgroup (WO S T)}
    (hL : LatHyp S T ψ Λ) (g : WO S T → ℂ) (hg : ∀ y u : WO S T, (∀ i j, infPart D (u i j) = 0) → g (y + u) = g y)
    (e : AE D) (he : IsSplitIdem D e) (u : WO S T) (hu : u ∈ Λ) (hh : IsHalf e u) :
    heisO ψ S T u (phiV S T ψ Λ g) = phiV S T ψ Λ g := by sorry
