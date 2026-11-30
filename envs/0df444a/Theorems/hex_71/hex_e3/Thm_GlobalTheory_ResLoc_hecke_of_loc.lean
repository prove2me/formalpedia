-- Prove2me | Theorems.hex_71.hex_e3.Thm_GlobalTheory_ResLoc_hecke_of_loc
-- name    : GlobalTheory.ResLoc.hecke_of_loc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:36:26.726683+00:00
-- url     : https://prove2.me/theorems/71e37856-baf1-5068-bb0b-3d883825120a
-- title:
--   Res Loc: hecke of loc
-- statement:
--   The Res Loc construction uses the hecke of loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousOfIota.lean#L76-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousOfIota.lean#L76-L108

import Mathlib
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NotMemPlacesOverOfNe
import Definitions.hex_28.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormEqOneOfCompact
import Definitions.hex_ee.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalStrongMultiplicityOneOfAnalytic
import Definitions.hex_51.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyFactorizationSemisimple
import Definitions.hex_bd.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitPlaceGoodSignature
import Definitions.hex_6f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfIota
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ResLoc
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain GlobalTheory.LocalInv
open GlobalTheory.IndefiniteRowSideFullHecke.NoLocalInvariantsRankParts GlobalTheory.ParamRep
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)

theorem GlobalTheory.ResLoc.hecke_of_loc (i : N.Loc) (x : N.X i) (π : A.CG R.r) (P : A.AV i) (hP : A.ptV i P = some x)
    {w : PlE H} (e3 : isoLoc N A (twistIso N A ([⟨R.r, π, 1⟩] ++ [muPart N A i]) A.etaTinv) w = A.locV i P w)
    (hw : SplitOut N i w) (hu : A.unr (A.locG (A.tw π A.etaTinv) w))
    {B : ValuationSubring N.Om} {σ : G H.E N.Om} (hBw : IsPlaceOver (F := H.E) B w)
    (hσ : IsFrob (F := H.E) B (normV w) σ) :
    (heckePol N i x w).map (iotaO N A i) =
      galPol A (A.lpTw (A.locG (A.tw π A.etaTinv) w) ((1 - (R.nV : ℝ)) / 2)) *
        ∏ c ∈ Finset.Icc 1 R.t, (X - C ((N.chi i c σ : (N.O i)ˣ) : N.O i)).map (iotaO N A i) := by sorry
