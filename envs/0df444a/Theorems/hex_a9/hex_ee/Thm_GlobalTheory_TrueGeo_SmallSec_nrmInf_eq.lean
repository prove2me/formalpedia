-- Prove2me | Theorems.hex_a9.hex_ee.Thm_GlobalTheory_TrueGeo_SmallSec_nrmInf_eq
-- name    : GlobalTheory.TrueGeo.SmallSec.nrmInf_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T18:45:56.045696+00:00
-- url     : https://prove2.me/theorems/a9eea687-f61d-5a2e-af78-86f4b6551dae
-- title:
--   Small Sec: nrm Inf eq
-- statement:
--   The Small Sec construction uses the nrm Inf eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsRatSecOfPull.lean#L284-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsRatSecOfPull.lean#L284-L311

import Mathlib
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_33.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointGeometricFibresFinite
import Definitions.hex_f5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsValuationSubringLiftOfSpecialFibre
import Definitions.hex_c1.hex_b2.Def_ReciprocityTheory_GaloisValuations_GlobalB
import Definitions.hex_77.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsRatSecOfPull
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar
open scoped Pointwise
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.SmallSec
variable {F : Type} [Field F] [NumberField F]
variable {C : CxSt F} {Y : Var F} (A : Adl C Y) {k τ : ℕ} {f : Y.Fn}

theorem GlobalTheory.TrueGeo.SmallSec.nrmInf_eq (σ : F →+* ℂ) (y : Pts Y σ) {g : Y.Fnˣ} (hg : (k • A.D).IsEqn (under y) g) {φ : ℝ}
    (hφ : ∀ f : Y.Fn, (k • A.D).RegularAt (under y) f →
      Real.exp (-(2 * k * (A.n : ℕ) * A.ci (InfinitePlace.mk σ))) *
          C.pn Y σ _ (C.mPow Y σ A.D k (A.m σ)) (C.cx Y σ f) y =
        ‖ratVal (f * (g : Y.Fn)) y‖ ^ 2 * Real.exp (-φ))
    (hf : RegAt (under y) (f * g ^ τ)) :
    A.nrmInf σ (τ * k * A.n) f y =
      Real.sqrt (‖valAt y.1 (f * g ^ τ)‖ ^ 2 * Real.exp (-(τ * φ))) := by sorry
