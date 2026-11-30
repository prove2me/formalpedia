-- Prove2me | Theorems.hex_a6.hex_e9.Thm_Formalism_L2_SG_Pf_rp_N_pre
-- name    : Formalism.L2.SG.Pf.rp_N_pre
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T09:57:50.876106+00:00
-- url     : https://prove2.me/theorems/a6e9d365-a005-4657-a576-4f1a3d597801
-- title:
--   Pf: rp N pre
-- statement:
--   The Pf construction uses the rp N pre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/RegUnitary.lean#L24-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/RegUnitary.lean#L24-L46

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
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
  {μ : Measure G} {Γ : Subgroup G} {D : Set G}

theorem Formalism.L2.SG.Pf.rp_N_pre [μ.IsMulLeftInvariant] [Countable Γ] (h : rr_FD μ Γ D) {g : G} (hg : RPres μ g) :
    μ ((fun x => x * g) ⁻¹' rr_N Γ D) = 0 := by sorry
