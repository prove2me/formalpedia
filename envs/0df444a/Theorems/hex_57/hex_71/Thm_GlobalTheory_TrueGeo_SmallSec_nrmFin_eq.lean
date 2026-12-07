-- Prove2me | Theorems.hex_57.hex_71.Thm_GlobalTheory_TrueGeo_SmallSec_nrmFin_eq
-- name    : GlobalTheory.TrueGeo.SmallSec.nrmFin_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T18:45:53.908376+00:00
-- url     : https://prove2.me/theorems/5771131c-90d9-51c2-be66-7f40eab2b721
-- title:
--   Small Sec: nrm Fin eq
-- statement:
--   The Small Sec construction uses the nrm Fin eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsRatSecOfPull.lean#L313-L330
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsRatSecOfPull.lean#L313-L330

import Mathlib
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_33.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointGeometricFibresFinite
import Definitions.hex_f5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsValuationSubringLiftOfSpecialFibre
import Definitions.hex_c1.hex_b2.Def_ReciprocityTheory_GaloisValuations_GlobalB
import Definitions.hex_77.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsRatSecOfPull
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

theorem GlobalTheory.TrueGeo.SmallSec.nrmFin_eq {v : HeightOneSpectrum (𝓞 F)} (e : Ext v) (y : AlgPt Y) {g : Y.Fnˣ}
    (hg : (k • A.D).IsEqn (below y.1) g)
    (hl : k * A.lg v e y =
      Real.log (e.w (valAt y.1 (((eqn A.D (below y.1))⁻¹ ^ k * g : Y.Fnˣ) : Y.Fn))))
    (hf : RegAt (below y.1) (f * g ^ τ)) :
    A.nrmFin v (τ * k * A.n) f e y = e.w (valAt y.1 (f * g ^ τ)) := by sorry
