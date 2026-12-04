-- Prove2me | Theorems.hex_6a.hex_7a.Thm_Formalism_L2_Fam_ThC_cpt_bas_ex
-- name    : Formalism.L2.Fam.ThC.cpt_bas_ex
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:59:12.411536+00:00
-- url     : https://prove2.me/theorems/6a7ad5ca-f712-5b26-b6e0-7071bca6c27e
-- title:
--   Th C: cpt bas ex
-- statement:
--   The Th C construction uses the cpt bas ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCOB.lean#L288-L333
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCOB.lean#L288-L333

import Definitions.hex_73.hex_c0.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCF
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_3b.hex_9a.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCOB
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

theorem Formalism.L2.Fam.ThC.cpt_bas_ex (V : HSp D) (hV : V.SigOK) (τ : D.what₂.Tau) :
    ∃ A : Matrix (Fin (V.sig (tauE D τ)).1 ⊕ Fin (V.sig (tauE D τ)).2) (Fin V.rank) ℂ,
      Aᴴ * Formalism.UG.Jpq (V.sig (tauE D τ)).1 (V.sig (tauE D τ)).2 * A = gramAt D V τ ∧
      ∀ a i j, (A * (basC V).map (tauE D τ)) a i ≠ 0 → (A * (basC V).map (tauE D τ)) a j ≠ 0 → i = j := by sorry
