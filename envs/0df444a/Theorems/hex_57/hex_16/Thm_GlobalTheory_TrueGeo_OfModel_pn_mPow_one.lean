-- Prove2me | Theorems.hex_57.hex_16.Thm_GlobalTheory_TrueGeo_OfModel_pn_mPow_one
-- name    : GlobalTheory.TrueGeo.OfModel.pn_mPow_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T18:39:31.338767+00:00
-- url     : https://prove2.me/theorems/57161b99-4135-5d9d-9b42-f6ade2e379a2
-- title:
--   Of Model: pn m Pow one
-- statement:
--   The Of Model construction uses the pn m Pow one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValAtAlgebraMap.lean#L113-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValAtAlgebraMap.lean#L113-L132

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_ae.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtAlgebraMap
import Theorems.hex_bf.hex_7c.Thm_GlobalTheory_ProjVar_Var_Met_SmoothOn_mPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.OfModel
variable {F : Type} [Field F] [NumberField F]
variable {Y : Var F} (M : TrueGeo.Model Y) (B : LB M.X)

theorem GlobalTheory.TrueGeo.OfModel.pn_mPow_one (C : CxSt F) (σ : F →+* ℂ) {Δ : Y.Dv} {L : LB Y.X} {r : L.ι → Y.Fnˣ} (hr : Presents Δ L r)
    (φ : Weight Y.str σ L) (y : Pts Y σ) {i : L.ι} (hi : under y ∈ L.U i) {f : Y.Fn}
    (hf : (1 • Δ).RegularAt (under y) f) :
    C.pn Y σ _ (C.mPow Y σ Δ 1 (C.ofWeight Y σ Δ L r hr φ)) (C.cx Y σ f) y =
      ‖ratVal (f * (r i : Y.Fn)) y‖ ^ 2 * Real.exp (-φ.φ i y) := by sorry
