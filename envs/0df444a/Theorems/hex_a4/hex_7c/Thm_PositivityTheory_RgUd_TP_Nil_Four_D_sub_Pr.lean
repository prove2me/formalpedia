-- Prove2me | Theorems.hex_a4.hex_7c.Thm_PositivityTheory_RgUd_TP_Nil_Four_D_sub_Pr
-- name    : PositivityTheory.RgUd.TP.Nil.Four.D_sub_Pr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T05:37:59.937017+00:00
-- url     : https://prove2.me/theorems/a47c3dbf-2468-5768-b514-993784cfd9eb
-- title:
--   Four: D sub Pr
-- statement:
--   The Four construction uses the D sub Pr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/IntegralParts/HaarFourierSupport/DistribHaarCharAdU.lean#L127-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/IntegralParts/HaarFourierSupport/DistribHaarCharAdU.lean#L127-L128

import Definitions.hex_5c.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_TranslInv
import Definitions.hex_a0.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_TraceEqZeroOfQZ
import Definitions.hex_ed.hex_04.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_TraceNilpotentConeProjection
import Definitions.hex_48.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBoxInvariantSnd
import Definitions.hex_82.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantAddChar
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_9f.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AddCharConductorIntegersContinuousNeOneStatement
import Definitions.hex_ab.hex_19.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_HaarFourierSupport_DistribHaarCharAdU
import Theorems.hex_3f.hex_5b.Thm_PositivityTheory_RgUd_T_Nil_Four_Phi2_D_sub_Pr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Matrix MeasureTheory GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Four
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.TP
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
  (τ : Matrix (Fin n) (Fin n) k →ₗ[k] k) (Z : Subalgebra k (Matrix (Fin n) (Fin n) k))
variable {τ Z}
variable (τ Z)
variable {τ Z}

theorem PositivityTheory.RgUd.TP.Nil.Four.D_sub_Pr (h : Hyp τ Z) (x : Matrix (Fin n) (Fin n) k) : D τ Z (x - Pr τ Z x) = 0 := by sorry
