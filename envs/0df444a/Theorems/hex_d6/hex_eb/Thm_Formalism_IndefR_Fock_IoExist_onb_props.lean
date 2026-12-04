-- Prove2me | Theorems.hex_d6.hex_eb.Thm_Formalism_IndefR_Fock_IoExist_onb_props
-- name    : Formalism.IndefR.Fock.IoExist.onb_props
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:14:07.913333+00:00
-- url     : https://prove2.me/theorems/d6ebe068-e68d-5193-a973-cf01437f06f2
-- title:
--   Io Exist: onb props
-- statement:
--   The Io Exist construction uses the onb props property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IoExist.lean#L424-L436
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IoExist.lean#L424-L436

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

theorem Formalism.IndefR.Fock.IoExist.onb_props (M : DSModel W S') (p : D.what₂.Tau → ℕ) (τ : D.what₂.Tau)
    (hε : ∀ i, M.ε τ i = decide ((i : ℕ) < p τ)) :
    (onb M τ)ᴴ * gramAt D W τ * onb M τ = sgnDiag p τ ∧ cart M τ * onb M τ = onb M τ * sgnDiag p τ := by sorry
