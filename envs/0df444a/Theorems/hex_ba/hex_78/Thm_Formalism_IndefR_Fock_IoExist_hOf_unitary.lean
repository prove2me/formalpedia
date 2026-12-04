-- Prove2me | Theorems.hex_ba.hex_78.Thm_Formalism_IndefR_Fock_IoExist_hOf_unitary
-- name    : Formalism.IndefR.Fock.IoExist.hOf_unitary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:56:30.205159+00:00
-- url     : https://prove2.me/theorems/ba78e763-21da-591f-a417-dfbdc496d83b
-- title:
--   Io Exist: h Of unitary
-- statement:
--   The Io Exist construction uses the h Of unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IoExist.lean#L346-L367
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IoExist.lean#L346-L367

import Definitions.hex_bc.hex_e2.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealKVCompatU
import Definitions.hex_1f.hex_45.Def_Formalism_LocalToGlobal_IndefiniteReal_FockModel2
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_3f.hex_c4.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IoExist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult Formalism.IndefR.Links
  Formalism.IndefR.WeilFull Formalism.IndefR.Fock.Exist Matrix
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.IoExist
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {V W : HSp D} {S' : D.what₂.Tau → SPar}

theorem Formalism.IndefR.Fock.IoExist.hOf_unitary {θ : InfFam D} (hθ : IsInfFam θ) (V : HSp D) (hV : ∀ τ, (gramAt D V τ).PosDef)
    (BV : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ) (hBV : ∀ τ, (BV τ)ᴴ * gramAt D V τ * BV τ = 1)
    (u : GA D V) (τ : D.what₂.Tau) : hOf θ V BV u τ ∈ Matrix.unitaryGroup (Fin V.rank) ℂ := by sorry
