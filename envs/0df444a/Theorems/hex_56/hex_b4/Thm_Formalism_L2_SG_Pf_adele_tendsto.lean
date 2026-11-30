-- Prove2me | Theorems.hex_56.hex_b4.Thm_Formalism_L2_SG_Pf_adele_tendsto
-- name    : Formalism.L2.SG.Pf.adele_tendsto
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:33:59.837434+00:00
-- url     : https://prove2.me/theorems/56b49eda-5cc7-5e59-a925-e45ae1252ed7
-- title:
--   Pf: adele tendsto
-- statement:
--   The Pf construction uses the adele tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/RegUnitary.lean#L306-L356
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/RegUnitary.lean#L306-L356

import Mathlib
import Definitions.hex_2b.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ProjRows
import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
import Definitions.hex_c5.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RegUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open MeasureTheory Set Filter Topology NumberField
open scoped ENNReal InnerProductSpace symmDiff
open Formalism.MainNotions.S Formalism.MainNotions.LeviCoordinates
variable (I : AutInst)

theorem Formalism.L2.SG.Pf.adele_tendsto (μf : Measure I.Gf) [SigmaFinite μf] {A : Set I.GA} (hA : MeasurableSet A)
    (hfin : I.muA μf A ≠ ∞) :
    Tendsto (fun g : I.Ginf => I.muA μf (A \ (fun x => x * ((g, 1) : I.GA)) ⁻¹' A)) (𝓝 1) (𝓝 0) := by sorry
