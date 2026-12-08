-- Prove2me | Theorems.hex_8e.hex_3f.Thm_GlobalTheory_GeoLevel_actLev_integral
-- name    : GlobalTheory.GeoLevel.actLev_integral
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T07:06:58.291882+00:00
-- url     : https://prove2.me/theorems/8e3fed15-5c95-58ea-a5cf-fde9ce894052
-- title:
--   Geo Level: act Lev integral
-- statement:
--   The Geo Level construction uses the act Lev integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ActLevMemCuspA.lean#L43-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ActLevMemCuspA.lean#L43-L59

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_2c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralFramedPointOfLevelMove
import Definitions.hex_8e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelActionMemCuspForms
import Definitions.hex_23.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevActMemMlat
import Definitions.hex_ce.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetReducedBlockEqResidueDet
import Definitions.hex_35.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActLevMemCuspA
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
  Formalism.L2.Pj Formalism.IndefR.FWT
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GeoLevel
variable {D : D7} {T : Core D} {j : ℕ} {G : Type} [Group G]
  {lev : G → ((T.Q.Dw j).La →ₗ[𝓞 D.host.E] (T.Q.Dw j).La) × ((T.Q.Dw j).La →ₗ[𝓞 D.host.E] (T.Q.Dw j).La)}

theorem GlobalTheory.GeoLevel.actLev_integral (h : LawsM T) (hj : InR D j) (hL : ActLev (Xo := T.Q.Xo j) T.Q.c lev)
    {a : (D.host.E →+* ℂ) × ℕ → ℕ} {n : ℕ} (g : G) {f : T.R j} (hf : f ∈ T.cuspA j a n)
    (hint : ∀ la (y : T.PtM j la), 0 ≤ y.1 f) (la : HeightOneSpectrum (𝓞 T.Q.c.F)) (y : T.PtM j la) :
    0 ≤ y.1 (actLev (Xo := T.Q.Xo j) T.Q.c lev g f) := by sorry
