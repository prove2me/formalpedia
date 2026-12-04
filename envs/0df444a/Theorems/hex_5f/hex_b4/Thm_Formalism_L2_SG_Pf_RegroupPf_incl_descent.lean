-- Prove2me | Theorems.hex_5f.hex_b4.Thm_Formalism_L2_SG_Pf_RegroupPf_incl_descent
-- name    : Formalism.L2.SG.Pf.RegroupPf.incl_descent
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T13:01:35.53108+00:00
-- url     : https://prove2.me/theorems/5fb49a88-b55b-5fec-a1ff-76e1ee4abff0
-- title:
--   Regroup Pf: incl descent
-- statement:
--   The Regroup Pf construction uses the incl descent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RegroupPfStabN.lean#L112-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RegroupPfStabN.lean#L112-L138

import Definitions.hex_42.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfOrbitAlg
import Definitions.hex_4b.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfStabN
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate ENNReal NNReal
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RegroupPf
open Formalism.L2.SG.FoldBound Formalism.L2.SG.PoincareSeriesSquareIntegrable NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp.KExpCut Formalism.L2.SG.Full
open Matrix
open scoped TensorProduct

theorem Formalism.L2.SG.Pf.RegroupPf.incl_descent (I : Formalism.MainNotions.S.AutInst) [Nontrivial (Af I.F)] (S : Set (Fin I.n → I.E)) (w : Fin I.n → I.E)
    (hw : Formalism.L2.SG.HidaSetting.incl I w ∈
      Submodule.span (I.E ⊗[I.F] Af I.F) (Formalism.L2.SG.HidaSetting.incl I '' S)) :
    w ∈ Submodule.span I.E S := by sorry
