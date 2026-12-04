-- Prove2me | Theorems.hex_67.hex_ee.Thm_P2M_PositivityTheory_ThKCT_Tate___val_43515a58e8c3
-- name    : P2M_PositivityTheory_ThKCT_Tate___val_43515a58e8c3
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:56:26.662656+00:00
-- url     : https://prove2.me/theorems/67ee261b-31ce-5918-b23f-a8877e00fc9a
-- title:
--   P2 M Positivity Theory Th KCT Tate   val 43515a58e8c3: P2 M Positivity Theory Th KCT Tate   val 43515a58e8c3
-- statement:
--   The P2 M Positivity Theory Th KCT Tate   val 43515a58e8c3 construction uses the P2 M Positivity Theory Th KCT Tate   val 43515a58e8c3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/TateAbs.lean#L51-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/TateAbs.lean#L51-L51

import Mathlib
import Definitions.hex_82.hex_5b.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaUniq
import Definitions.hex_74.hex_6c.Def_Development_WeilBound_ThetaLifts_SmallCones_IdeleTop
import Definitions.hex_f7.hex_af.Def_GroundTheory_GlobalFields_TateThesis_GlobalZeta
import Definitions.hex_6f.hex_39.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_EllipticTorusNorm
import Definitions.hex_7a.hex_b1.Def_Development_WeilBound_ThetaLifts_SmallCones_TateAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GroundTheory.Global GroundTheory.Global.AdeleBaseChange
open PositivityTheory.ThKCT.Tate
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_PositivityTheory_ThKCT_Tate___val_43515a58e8c3 (l : (AE F E)ˣ) : ((Ψ F E l : IdeleGroup E) : AdeleRing (𝓞 E) E) = Φ F E l := by sorry

alias «PositivityTheory».«ThKCT».«Tate».«Ψ_val» := P2M_PositivityTheory_ThKCT_Tate___val_43515a58e8c3
