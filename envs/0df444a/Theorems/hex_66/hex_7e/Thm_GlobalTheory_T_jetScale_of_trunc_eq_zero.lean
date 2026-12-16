-- Prove2me | Theorems.hex_66.hex_7e.Thm_GlobalTheory_T_jetScale_of_trunc_eq_zero
-- name    : GlobalTheory.T.jetScale_of_trunc_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T14:56:55.434231+00:00
-- url     : https://prove2.me/theorems/667e145d-5e20-54df-9388-fe3f1ba48111
-- title:
--   T: jet Scale of trunc eq zero
-- statement:
--   The T construction uses the jet Scale of trunc eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/JetScaleOfTruncEqZeroStatement.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/JetScaleOfTruncEqZeroStatement.lean#L19-L21

import Mathlib
import Definitions.hex_43.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetScaleOfTruncEqZero
import Mathlib
import Definitions.hex_16.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulCoeEqZero
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_64.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetScaleOfTruncEqZeroStatement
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory Formalism.L2.Pj GlobalTheory.Serre GlobalTheory.RayEv GlobalTheory.ExpUniqCh0
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.jetScale_of_trunc_eq_zero : ∀ {S : Type} [CommRing S] {ρ : Type} (m : ℕ) (c : S) (p : Jet S ρ (m + 1)),
    (jetTrunc : Jet S ρ (m + 1) →ₐ[S] Jet S ρ m) p = 0 → jetScale (fun _ => c) p = c ^ (m + 1) • p := by sorry
