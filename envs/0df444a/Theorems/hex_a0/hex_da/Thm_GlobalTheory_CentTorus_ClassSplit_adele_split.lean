-- Prove2me | Theorems.hex_a0.hex_da.Thm_GlobalTheory_CentTorus_ClassSplit_adele_split
-- name    : GlobalTheory.CentTorus.ClassSplit.adele_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:11:40.238635+00:00
-- url     : https://prove2.me/theorems/a0da7182-ee53-5369-9f69-6166399e80ab
-- title:
--   Class Split: adele split
-- statement:
--   The Class Split construction uses the adele split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteOfSurjective.lean#L36-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteOfSurjective.lean#L36-L42

import Mathlib
import Definitions.hex_65.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSimR
import Definitions.hex_b8.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDoubleCosetOfInvolutive
import Definitions.hex_e4.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousFiniteAdeleEquivRatIntStatement
import Definitions.hex_09.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousRestrStatement
import Definitions.hex_af.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatFiniteAdelesSplitAwayFromPrimePadicStatement
import Definitions.hex_f9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOfSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.CentTorus
open scoped TensorProduct
open GlobalTheory GlobalTheory.CentTorus GlobalTheory.CentTorus.ClassSplit

theorem GlobalTheory.CentTorus.ClassSplit.adele_split (p : ℕ) [Fact p.Prime] :
    ∃ (π₁ : FiniteAdeleRing (𝓞 ℚ) ℚ →ₐ[ℚ] AfP p) (π₂ : FiniteAdeleRing (𝓞 ℚ) ℚ →ₐ[ℚ] ℚ_[p]),
      Continuous π₁ ∧ Continuous π₂ ∧ Function.Bijective (fun a => (π₁ a, π₂ a)) := by sorry
