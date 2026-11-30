-- Prove2me | Theorems.hex_bd.hex_6a.Thm_P2M_PositivityTheory_Rg_Sw_AbsSt_I_eq_of_sL__b3c523e9945b
-- name    : P2M_PositivityTheory_Rg_Sw_AbsSt_I_eq_of_sL__b3c523e9945b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:38:47.630288+00:00
-- url     : https://prove2.me/theorems/bd6a58f5-a02f-5d72-96d9-7d1c5debee71
-- title:
--   P2 M Positivity Theory Rg Sw Abs St I eq of s L  b3c523e9945b: P2 M Positivity Theory Rg Sw Abs St I eq of s L  b3c523e9945b
-- statement:
--   The P2 M Positivity Theory Rg Sw Abs St I eq of s L  b3c523e9945b construction uses the P2 M Positivity Theory Rg Sw Abs St I eq of s L  b3c523e9945b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/GenCoreP.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/GenCoreP.lean#L21-L28

import Mathlib
import Definitions.hex_05.hex_61.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_FarRightC
import Definitions.hex_76.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ImportsAlt
import Definitions.hex_36.hex_bf.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_FarRightAlt
import Definitions.hex_ee.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ContinuousSecondCayleyBlockMap
import Definitions.hex_d0.hex_2e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_GenCoreP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology
open scoped NNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
open PositivityTheory.Rg.Sw GlobalTheory.Cont
variable {m n : ℕ} {ε : Fin m → Bool} {c t : ℝ} {p q : ℕ} {e : ℤ} {sL : PX m n →ₗ[ℂ] (GR n → ℂ)}
  {ρ : GR n → PX m n →ₗ[ℂ] PX m n} {G : Type} [Group G] [TopologicalSpace G] {Pp Γ : Subgroup G} {ι : GR n →* G}
  {s₀ : ℂ} {Ht : G → ℝ≥0} {sec I : PX m n →ₗ[ℂ] (G → ℂ)}

theorem P2M_PositivityTheory_Rg_Sw_AbsSt_I_eq_of_sL__b3c523e9945b (hS : SecZero) (hLC : LC) (hL : LocData ε c t p q e sL ρ) (hD : GlobCore ε c sL ρ G Pp Γ ι s₀ Ht sec I)
    {Q Q' : PX m n} (h : ∀ y, sL Q y = sL Q' y) (g : G) : I Q g = I Q' g := by sorry

alias «PositivityTheory».«Rg».«Sw».«AbsSt».«I_eq_of_sL'» := P2M_PositivityTheory_Rg_Sw_AbsSt_I_eq_of_sL__b3c523e9945b
