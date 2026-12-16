-- Prove2me | Theorems.hex_b2.hex_0d.Thm_GlobalTheory_TorRef_posPart_evalR
-- name    : GlobalTheory.TorRef.posPart_evalR
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:45:47.243984+00:00
-- url     : https://prove2.me/theorems/b20d4ca9-06e3-5fbc-9b38-c52243036ae4
-- title:
--   Tor Ref: pos Part eval R
-- statement:
--   The Tor Ref construction uses the pos Part eval R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RefinementHolds.lean#L25-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RefinementHolds.lean#L25-L25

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
variable {O : Type} [CommRing O]
variable (φ : InvFun O) {X : Type} [AddCommGroup X] [Module O X] [Module.Finite O X]

theorem GlobalTheory.TorRef.posPart_evalR (B : X →ₗ[ℤ] X →ₗ[ℤ] ℝ) : evalR (posPart φ) B = max (evalR φ B) 0 := by sorry
