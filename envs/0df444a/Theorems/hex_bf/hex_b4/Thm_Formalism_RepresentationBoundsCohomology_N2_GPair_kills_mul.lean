-- Prove2me | Theorems.hex_bf.hex_b4.Thm_Formalism_RepresentationBoundsCohomology_N2_GPair_kills_mul
-- name    : Formalism.RepresentationBoundsCohomology.N2.GPair.kills_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:10:31.831997+00:00
-- url     : https://prove2.me/theorems/bfb4ddd6-717b-59cb-9243-c6e64d04779c
-- title:
--   GPair: kills mul
-- statement:
--   The GPair construction uses the kills mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/LagrangeExtensionCocycles/ExtensionCocycleProofs/MemSpanOfFrobeniusMemSpan.lean#L120-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/LagrangeExtensionCocycles/ExtensionCocycleProofs/MemSpanOfFrobeniusMemSpan.lean#L120-L124

import Definitions.hex_6d.hex_fa.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_Statement
import Definitions.hex_88.hex_54.Def_Formalism_LagrangeIdealLifts_LiftLagrangeIdealInt
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_d7.hex_b4.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_MemSpanOfFrobeniusMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2
open Polynomial
variable {ℓ : ℕ} [Fact ℓ.Prime] {A : Type} [CommRing A] [Algebra ℤ_[ℓ] A] {G : GBase ℓ A}
  {D : Type} [AddCommGroup D] [Module A D] [Module ℤ_[ℓ] D] [IsScalarTower ℤ_[ℓ] A D]

theorem Formalism.RepresentationBoundsCohomology.N2.GPair.kills_mul (P : GPair G D) {a : A} (b : A) (h : P.Kills a) : P.Kills (b * a) := by sorry
