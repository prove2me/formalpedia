-- Prove2me | Theorems.hex_7a.hex_c3.Thm_GlobalTheory_WeilDeligne_MonodromyThm_near_mem_nhds
-- name    : GlobalTheory.WeilDeligne.MonodromyThm.near_mem_nhds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:43:29.527526+00:00
-- url     : https://prove2.me/theorems/7ac360f5-b417-5f08-a077-f86376148121
-- title:
--   Monodromy Thm: near mem nhds
-- statement:
--   The Monodromy Thm construction uses the near mem nhds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeilDeligneParamMonodromyEqZeroIff.lean#L275-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeilDeligneParamMonodromyEqZeroIff.lean#L275-L280

import Mathlib
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_27.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfMapEq
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneParamMonodromyEqZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module IsNilpotent
open GlobalTheory GlobalTheory.WeilDeligne
open GlobalTheory.WeilDeligne.MonodromyThm
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
variable {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n] [DecidableEq n]
variable {r : G E Ω →* GL n (Qbar l)}
omit [NumberField E] [IsAlgClosure E Ω]

theorem GlobalTheory.WeilDeligne.MonodromyThm.near_mem_nhds (hr : Continuous fun g => (r g : Matrix n n (Qbar l))) {ε : ℝ} (hε : 0 < ε) :
    {g | ∀ i j, ‖((r g : Matrix n n (Qbar l)) - 1) i j‖ < ε} ∈ nhds (1 : G E Ω) := by sorry
