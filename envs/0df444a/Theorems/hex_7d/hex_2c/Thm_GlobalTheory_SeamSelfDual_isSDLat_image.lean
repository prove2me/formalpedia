-- Prove2me | Theorems.hex_7d.hex_2c.Thm_GlobalTheory_SeamSelfDual_isSDLat_image
-- name    : GlobalTheory.SeamSelfDual.isSDLat_image
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:28:31.177213+00:00
-- url     : https://prove2.me/theorems/7d2c9f7a-09b2-563b-b418-5692a41cbfa4
-- title:
--   Seam Self Dual: is SDLat image
-- statement:
--   The Seam Self Dual construction uses the is SDLat image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianLatticeTransportPreservesSelfDual.lean#L71-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianLatticeTransportPreservesSelfDual.lean#L71-L81

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_29.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapMemSpanField
import Definitions.hex_f2.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeTransportPreservesSelfDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
open GlobalTheory GlobalTheory.SeamSelfDual
variable {E E' : Type} [Field E] [Field E'] (f : E ≃+* E') {n : ℕ}

theorem GlobalTheory.SeamSelfDual.isSDLat_image [NumberField E] [NumberField E'] [StarRing E] [StarRing E']
    (hf : ∀ x, f (star x) = star (f x)) (L : Submodule (𝓞 E) (Fin n → E)) (hL : IsSDLat E n L) :
    IsSDLat E' n (Submodule.span (𝓞 E')
      ((fun (x : Fin n → E) (i : Fin n) => f (x i)) '' (L : Set (Fin n → E)))) := by sorry
