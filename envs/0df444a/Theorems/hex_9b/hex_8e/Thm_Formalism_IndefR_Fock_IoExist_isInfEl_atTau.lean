-- Prove2me | Theorems.hex_9b.hex_8e.Thm_Formalism_IndefR_Fock_IoExist_isInfEl_atTau
-- name    : Formalism.IndefR.Fock.IoExist.isInfEl_atTau
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:56:44.992295+00:00
-- url     : https://prove2.me/theorems/9b8eed8a-d6ef-5833-b788-e7f856485024
-- title:
--   Io Exist: is Inf El at Tau
-- statement:
--   The Io Exist construction uses the is Inf El at Tau property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IoExist.lean#L382-L392
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IoExist.lean#L382-L392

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

theorem Formalism.IndefR.Fock.IoExist.isInfEl_atTau {θ : InfFam D} (hθ : IsInfFam θ) (W : HSp D) (τ : D.what₂.Tau)
    (g : Matrix (Fin W.rank) (Fin W.rank) ℂ) (hg : gᴴ * gramAt D W τ * g = gramAt D W τ)
    (G : D.what₂.Tau → Matrix (Fin W.rank) (Fin W.rank) ℂ) (hG : G τ = g) (hG' : ∀ τ', τ' ≠ τ → G τ' = 1) :
    IsInfEl θ W G (atTau θ W τ g) := by sorry
