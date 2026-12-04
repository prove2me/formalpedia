-- Prove2me | Theorems.hex_5b.hex_db.Thm_Formalism_L2_Fam_ThC_cpt_ex
-- name    : Formalism.L2.Fam.ThC.cpt_ex
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:03:53.383509+00:00
-- url     : https://prove2.me/theorems/5bdb3e09-1517-59f6-b1d5-e068b8959fb7
-- title:
--   Th C: cpt ex
-- statement:
--   The Th C construction uses the cpt ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCW.lean#L268-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCW.lean#L268-L271

import Definitions.hex_3b.hex_9a.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCOB
import Definitions.hex_ce.hex_ff.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ}

theorem Formalism.L2.Fam.ThC.cpt_ex (V : HSp D) (hV : V.SigOK) (τ : D.what₂.Tau) :
    ∃ A : Matrix (Fin (V.sig (tauE D τ)).1 ⊕ Fin (V.sig (tauE D τ)).2) (Fin V.rank) ℂ,
      Aᴴ * Formalism.UG.Jpq (V.sig (tauE D τ)).1 (V.sig (tauE D τ)).2 * A = gramAt D V τ := by sorry
