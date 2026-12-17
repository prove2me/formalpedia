-- Prove2me | Theorems.hex_a2.hex_1b.Thm_GlobalTheory_LocM_LatNorm_tanEv_incl_res
-- name    : GlobalTheory.LocM.LatNorm.tanEv_incl_res
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:38:50.414745+00:00
-- url     : https://prove2.me/theorems/a21bb016-b2da-59e4-815f-6099515fd226
-- title:
--   Lat Norm: tan Ev incl res
-- statement:
--   The Lat Norm construction uses the tan Ev incl res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeStepFrameFiber.lean#L42-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeStepFrameFiber.lean#L42-L46

import Mathlib
import Definitions.hex_51.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsPrincipalMapDifferent
import Definitions.hex_48.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDROfAllStepsHold
import Definitions.hex_76.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepHoldsLocalTangentFrames
import Definitions.hex_d9.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsMapUnique
import Definitions.hex_4c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepAt
import Definitions.hex_b1.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeStepFrameFiber
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.LatNorm
open GlobalTheory.Twist (resM app_resM)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}

theorem GlobalTheory.LocM.LatNorm.tanEv_incl_res {B : Mdl Y i₀} (L : Lat B) {k : Type} [CommRing k] {x : Sp k ⟶ B.X}
    {v : Sp (DualNumber k) ⟶ B.t.G.left} (hv : IsTanAtG B.t x v) {V O : B.X.Opens} (hOV : O ≤ V)
    (h : ⊤ ≤ x ⁻¹ᵁ V) (hO : ⊤ ≤ x ⁻¹ᵁ O) (s : Γ(L.N.toMod, V)) :
    tanEv B.t hv h (L.N.incl.app V s) = tanEv B.t hv hO (L.N.incl.app O (resM _ hOV s)) := by sorry
