-- Prove2me | Theorems.hex_53.hex_36.Thm_P2M_PositivityTheory_ThKG_Loc_Cone_Id_idealId__1d97e18e2d41
-- name    : P2M_PositivityTheory_ThKG_Loc_Cone_Id_idealId__1d97e18e2d41
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:28:17.502731+00:00
-- url     : https://prove2.me/theorems/5336a34c-18eb-5624-bf6e-3a8d0a5bc09c
-- title:
--   P2 M Positivity Theory Th KG Loc Cone Id ideal Id  1d97e18e2d41: P2 M Positivity Theory Th KG Loc Cone Id ideal Id  1d97e18e2d41
-- statement:
--   The P2 M Positivity Theory Th KG Loc Cone Id ideal Id  1d97e18e2d41 construction uses the P2 M Positivity Theory Th KG Loc Cone Id ideal Id  1d97e18e2d41 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ConeShifts/IdealId0.lean#L49-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ConeShifts/IdealId0.lean#L49-L73

import Definitions.hex_e1.hex_a8.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_IdealB
import Definitions.hex_b5.hex_f7.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_IdealStmt
import Definitions.hex_4a.hex_26.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_IdealId0
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_cf.hex_82.Thm_GlobalTheory_StdDual_codiff_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone PositivityTheory.ThKG.Loc.Cone.Id
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes WithZero
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Idele
open Formalism.L2.Host (IsUnitAt IsUnifAt atFin unif unif_spec)
open FractionalIdeal (count)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open GlobalTheory.StdDual (codiff codiff_ne_zero)

theorem P2M_PositivityTheory_ThKG_Loc_Cone_Id_idealId__1d97e18e2d41 : IdealId' := by sorry

alias «PositivityTheory».«ThKG».«Loc».«Cone».«Id».«idealId'» := P2M_PositivityTheory_ThKG_Loc_Cone_Id_idealId__1d97e18e2d41
