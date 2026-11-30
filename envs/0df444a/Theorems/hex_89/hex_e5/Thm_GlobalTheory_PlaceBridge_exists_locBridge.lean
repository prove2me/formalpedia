-- Prove2me | Theorems.hex_89.hex_e5.Thm_GlobalTheory_PlaceBridge_exists_locBridge
-- name    : GlobalTheory.PlaceBridge.exists_locBridge
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T05:43:54.353058+00:00
-- url     : https://prove2.me/theorems/89e508a1-68d0-4f07-ad20-341540f3875c
-- title:
--   Place Bridge: exists loc Bridge
-- statement:
--   The Place Bridge construction uses the exists loc Bridge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteDimensionalAdjoinRange.lean#L303-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteDimensionalAdjoinRange.lean#L303-L325

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.MemN NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
noncomputable section
open GlobalTheory GlobalTheory.PlaceBridge
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.PlaceBridge.exists_locBridge : ∀ (l : ℕ) [Fact l.Prime] (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (w : HeightOneSpectrum (𝓞 E)) (A : ValuationSubring Ω), w ∈ placesOver E l → IsPlaceOver A w → ∃ (j : Ω →+* Loc.Om l) (L0 : Loc.FinExt l), (∀ x, x ∈ A ↔ ‖j x‖ ≤ 1) ∧ ∀ LL : Loc.FinExt l, L0.1 ≤ LL.1 → ∃ Bw : LocBridge l E Ω (Dec (F := E) A) ↥(Loc.OL LL), Bw.j = j ∧ Bw.LL = LL ∧ (Bw.Kw.1 = IntermediateField.adjoin ℚ_[l] (Set.range fun x : E => j (algebraMap E Ω x))) ∧ ∀ x : ↥(Loc.OL LL), ((Bw.toLL x : ↥Bw.LL.1) : Loc.Om l) = ((x : ↥LL.1) : Loc.Om l) := by sorry
