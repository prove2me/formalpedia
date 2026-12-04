-- Prove2me | Theorems.hex_af.hex_4f.Thm_Formalism_IndefR_Eqv_pull_heisO
-- name    : Formalism.IndefR.Eqv.pull_heisO
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:45:45.258021+00:00
-- url     : https://prove2.me/theorems/af4fec6f-bd0e-5a14-bbe5-caaadfbb7e8e
-- title:
--   Eqv: pull heis O
-- statement:
--   The Eqv construction uses the pull heis O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/IsThetaFunOPull.lean#L79-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/IsThetaFunOPull.lean#L79-L87

import Definitions.hex_fa.hex_2e.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_FuncSt
import Definitions.hex_27.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumLemmas
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Definitions.hex_08.hex_5c.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_IsThetaFunOPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField
open scoped TensorProduct ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.Eqv.pull_heisO (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (g : GA D S) (h : GA D T) (w₀ : WO S T)
    (f : WO S T → ℂ) :
    pull S T g h (heisO ψ S T w₀ f) = heisO ψ S T (actO S T g⁻¹ h⁻¹ w₀) (pull S T g h f) := by sorry
