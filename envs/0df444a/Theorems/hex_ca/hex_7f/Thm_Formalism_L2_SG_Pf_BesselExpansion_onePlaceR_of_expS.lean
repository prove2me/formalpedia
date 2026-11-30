-- Prove2me | Theorems.hex_ca.hex_7f.Thm_Formalism_L2_SG_Pf_BesselExpansion_onePlaceR_of_expS
-- name    : Formalism.L2.SG.Pf.BesselExpansion.onePlaceR_of_expS
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:47:18.874353+00:00
-- url     : https://prove2.me/theorems/ca7fa5cb-5d29-41c8-8697-6d8afc632b51
-- title:
--   Bessel Expansion: one Place R of exp S
-- statement:
--   The Bessel Expansion construction uses the one Place R of exp S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BesselExpansion.lean#L216-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BesselExpansion.lean#L216-L257

import Definitions.hex_06.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_WeightedUniformRotatedOfExpansion
import Definitions.hex_b8.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants
import Definitions.hex_ed.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BesselExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BesselExpansion
open MeasureTheory Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.BesselShellMomentBounds Formalism.MainNotions.RotatedPoints Formalism.MainNotions.S.Pv.Frames
variable (D : D7)
variable {D}

theorem Formalism.L2.SG.Pf.BesselExpansion.onePlaceR_of_expS {Ch Cg dist dist' dinf' C1 C2 p : ℝ} {A e : ℕ}
    {P : ∀ (T T' : ℕ) (b : ℝ), BData D Ch Cg T T' b dist → Prop}
    (hCg : 2 ≤ Cg) (hQ : QExpAtS D Ch Cg dist P dist' dinf' A C1 e p) (hB : BpRealS D Ch Cg dist' dinf' A C2 e) :
    OnePlaceR D Ch Cg dist P A (2 * C1 + C2) e p := by sorry
