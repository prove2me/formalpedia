-- Prove2me | Theorems.hex_bc.hex_0a.Thm_Formalism_FourierDecayAlt_P_PBASM_uInv_zero_eq_self
-- name    : Formalism.FourierDecayAlt.P.PBASM.uInv_zero_eq_self
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:52:42.951163+00:00
-- url     : https://prove2.me/theorems/bc0a0e87-1fc5-5d16-a7be-ea94cbc726ad
-- title:
--   PBASM: u Inv zero eq self
-- statement:
--   The PBASM construction uses the u Inv zero eq self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IntegralBoundOfParts.lean#L15-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IntegralBoundOfParts.lean#L15-L32

import Definitions.hex_e1.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BuiltBoundsCompactOfParts
import Definitions.hex_64.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GramLocSetCApp
import Definitions.hex_49.hex_61.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GramLocTendsto
import Definitions.hex_a3.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SizeAtMinusW
import Definitions.hex_d0.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralBoundOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBASM
open Formalism.FourierDecayAlt NumberField MeasureTheory Filter Topology Formalism.QuantumDeterminants
open scoped ComplexConjugate
noncomputable section
open Classical

theorem Formalism.FourierDecayAlt.P.PBASM.uInv_zero_eq_self {X : Type} [AddCommGroup X] [Module ℂ X] :
    ∀ (w : List C.Letter) (x : Wd.Ix (Fin w.length) → X), KB.uInv (0 : ℂ) w x = x
  := by sorry
