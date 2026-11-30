-- Prove2me | Theorems.hex_7c.hex_d9.Thm_Formalism_L2_SG_Pf_rp_inst_inv
-- name    : Formalism.L2.SG.Pf.rp_inst_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T09:22:12.679103+00:00
-- url     : https://prove2.me/theorems/7cd927a5-0aa0-4b1d-b2ae-a628951f7453
-- title:
--   Pf: rp inst inv
-- statement:
--   The Pf construction uses the rp inst inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/RegUnitary.lean#L278-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/RegUnitary.lean#L278-L282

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

theorem Formalism.L2.SG.Pf.rp_inst_inv (μf : Measure I.Gf) [SigmaFinite μf] (g : I.Ginf) :
    RPres (I.muA μf) (((g, 1) : I.GA)⁻¹) := by sorry
