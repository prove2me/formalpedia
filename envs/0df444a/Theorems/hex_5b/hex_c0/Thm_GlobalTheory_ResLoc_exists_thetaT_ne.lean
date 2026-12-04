-- Prove2me | Theorems.hex_5b.hex_c0.Thm_GlobalTheory_ResLoc_exists_thetaT_ne
-- name    : GlobalTheory.ResLoc.exists_thetaT_ne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T07:20:07.961057+00:00
-- url     : https://prove2.me/theorems/5bc0fb86-0e67-5e36-b268-d801aac11a24
-- title:
--   Res Loc: exists theta T ne
-- statement:
--   The Res Loc construction uses the exists theta T ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PairsOfTransport.lean#L156-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PairsOfTransport.lean#L156-L161

import Mathlib
import Definitions.hex_a6.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaLiftHasPointAtLocalisationSamePlace
import Definitions.hex_8f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HoweThetaLiftComponents
import Definitions.hex_97.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PairsOfTransport
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
open GlobalTheory.LiftPoint
noncomputable section
open GlobalTheory GlobalTheory.ResLoc

theorem GlobalTheory.ResLoc.exists_thetaT_ne {D : D7} (hd : DV.LamDef D) {μ : D.what₂.Tup} {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) {σ : D.what₂.FT}
    (hσ : D.what₂.isot j σ ≠ ⊥) (hp : 0 < D.what₂.lamP μ j σ) : ∃ f ∈ D.what₂.isot j σ, D.what₂.thetaT μ j f ≠ 0 := by sorry
