-- Prove2me | Theorems.hex_4d.hex_26.Thm_P2M_PositivityTheory_ThKEnd_Orth_I_smul__258bde5be55d
-- name    : P2M_PositivityTheory_ThKEnd_Orth_I_smul__258bde5be55d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:09:37.063771+00:00
-- url     : https://prove2.me/theorems/4d26d792-7700-5da1-94f7-c63cc9771fa6
-- title:
--   P2 M Positivity Theory Th KEnd Orth I smul  258bde5be55d: P2 M Positivity Theory Th KEnd Orth I smul  258bde5be55d
-- statement:
--   The P2 M Positivity Theory Th KEnd Orth I smul  258bde5be55d construction uses the P2 M Positivity Theory Th KEnd Orth I smul  258bde5be55d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/OrthogonalDecomposition/LocDecompOf.lean#L85-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/OrthogonalDecomposition/LocDecompOf.lean#L85-L86

import Definitions.hex_5a.hex_77.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_OrthogonalDecomposition_PairLocOf
import Definitions.hex_61.hex_6e.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_OrthogonalDecomposition_Imports
import Definitions.hex_d3.hex_4f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SchToPol
import Definitions.hex_3d.hex_02.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_OrthogonalDecomposition_LocDecompOf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Orth
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.Dbl
open PositivityTheory.ThKEst GlobalTheory.SplitFlip PositivityTheory.KCo
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {B : Base F E} {n d : ℕ} {X : Spc F E n} {W : Spc F E d} {M : Model σ X W} {χX χW : Chr F E} {om : Rep σ X W}
  {r s r' s' : ℕ}

theorem P2M_PositivityTheory_ThKEnd_Orth_I_smul__258bde5be55d (c : ℂ) (Φ : Fn F n d) : M.I om (c • Φ) = c • M.I om Φ := by sorry

alias «PositivityTheory».«ThKEnd».«Orth».«I_smul'» := P2M_PositivityTheory_ThKEnd_Orth_I_smul__258bde5be55d
