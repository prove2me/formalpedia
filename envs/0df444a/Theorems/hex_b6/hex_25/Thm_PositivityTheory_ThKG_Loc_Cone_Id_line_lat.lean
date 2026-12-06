-- Prove2me | Theorems.hex_b6.hex_25.Thm_PositivityTheory_ThKG_Loc_Cone_Id_line_lat
-- name    : PositivityTheory.ThKG.Loc.Cone.Id.line_lat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:15:16.5086+00:00
-- url     : https://prove2.me/theorems/b6255a50-9ea9-5625-8e27-81a43276107d
-- title:
--   Id: line lat
-- statement:
--   The Id construction uses the line lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ConeShifts/IdealB.lean#L255-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ConeShifts/IdealB.lean#L255-L299

import Definitions.hex_3b.hex_71.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_IdealA
import Definitions.hex_e1.hex_a8.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_IdealB
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_cf.hex_82.Thm_GlobalTheory_StdDual_codiff_ne_zero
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
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone PositivityTheory.ThKG.Loc.Cone.Id
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes WithZero
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Idele
open Formalism.L2.Host (IsUnitAt IsUnifAt atFin unif unif_spec)
open FractionalIdeal (count)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open GlobalTheory.StdDual (codiff codiff_ne_zero)
variable (hσ : ∀ x, σ (σ x) = x)

theorem PositivityTheory.ThKG.Loc.Cone.Id.line_lat {n d : ℕ} {X : Spc F E n} {W : Spc F E d} {x : Fin n → E} {y : Fin d → E} {𝔭 𝔮 : FI E} (hx : Line X.L x 𝔭)
    (hy : Line W.L y 𝔮) (v : Pl F) (c : AE F E) :
    c • Matrix.vecMulVec (incV F x) (incV F y) ∈ latAtV X W v ↔ c ∈ Lat (𝔭 * 𝔮) v := by sorry
