-- Prove2me | Theorems.hex_87.hex_4d.Thm_Formalism_L2_Fam_ThC_gram_basC
-- name    : Formalism.L2.Fam.ThC.gram_basC
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:01:47.325796+00:00
-- url     : https://prove2.me/theorems/874d2fbc-c614-548b-844a-47b884b9294d
-- title:
--   Th C: gram bas C
-- statement:
--   The Th C construction uses the gram bas C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCOB.lean#L219-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCOB.lean#L219-L233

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

theorem Formalism.L2.Fam.ThC.gram_basC (V : HSp D) (τ : D.what₂.Tau) :
    ((basC V).map (tauE D τ))ᴴ * gramAt D V τ * (basC V).map (tauE D τ) =
      Matrix.diagonal fun i => (lenAt V τ i : ℂ) := by sorry
