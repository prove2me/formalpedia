-- Prove2me | Theorems.hex_c3.hex_dd.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_tendsto_fin
-- name    : Formalism.IndefR.Fin.LevelGroupLemmas.tendsto_fin
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:57:00.508972+00:00
-- url     : https://prove2.me/theorems/c3ddd84b-6b67-5828-aacd-e65043beb4c5
-- title:
--   Level Group Lemmas: tendsto fin
-- statement:
--   The Level Group Lemmas construction uses the tendsto fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/FstACoordOfInfPart.lean#L74-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/FstACoordOfInfPart.lean#L74-L75

import Definitions.hex_23.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ActsLinOfSplitLin
import Definitions.hex_52.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemUniq
import Definitions.hex_33.hex_d7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TendstoCut
import Definitions.hex_03.hex_57.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FstACoordOfInfPart
import Theorems.hex_16.hex_2a.Thm_UpperTheory_Reformulated_B_Qi11_tendsto_fin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open Filter Topology Classical
open scoped TensorProduct
open Formalism.IndefR.Datum
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F : Type} [Field F] [NumberField F]

theorem Formalism.IndefR.Fin.LevelGroupLemmas.tendsto_fin (y : Af F) : Tendsto (fun A : Finset (HeightOneSpectrum (𝓞 F)) => (1 - sglS A) * y) atTop (𝓝 0) := by sorry
