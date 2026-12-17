-- Prove2me | Theorems.hex_d1.hex_5d.Thm_GlobalTheory_TorRef_linearOn_posPart_iff
-- name    : GlobalTheory.TorRef.linearOn_posPart_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:46:00.712721+00:00
-- url     : https://prove2.me/theorems/d15d3367-542c-5243-b86e-1fa711d50277
-- title:
--   Tor Ref: linear On pos Part iff
-- statement:
--   The Tor Ref construction uses the linear On pos Part iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RefinementHolds.lean#L54-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RefinementHolds.lean#L54-L59

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_d8.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFineInvariantFan
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_99.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RefinementHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ShFam
open GlobalTheory GlobalTheory.TorRef
variable {O : Type} [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] {bar : O → O} {φ : InvFun O}
  {X : Type} [AddCommGroup X] [Module O X] [Module.Finite O X]

theorem GlobalTheory.TorRef.linearOn_posPart_iff (hF : IsPolFanOn bar φ X) {m : ℕ} {γ : Fin m → LinearMap.BilinForm ℤ X}
    (hm : ∀ i, γ i ∈ balForms bar X) (hn : ∀ i y, 0 ≤ γ i y y) : (posPart φ).LinearOn γ ↔ φ.LinearOn γ := by sorry
