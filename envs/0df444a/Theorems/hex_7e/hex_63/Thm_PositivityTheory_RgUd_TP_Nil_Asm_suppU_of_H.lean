-- Prove2me | Theorems.hex_7e.hex_63.Thm_PositivityTheory_RgUd_TP_Nil_Asm_suppU_of_H
-- name    : PositivityTheory.RgUd.TP.Nil.Asm.suppU_of_H
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:37:49.845963+00:00
-- url     : https://prove2.me/theorems/7e6366a9-00d1-5c56-b42c-3f8d5d782193
-- title:
--   Asm: supp U of H
-- statement:
--   The Asm construction uses the supp U of H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/IntegralParts/BezoutHypotheses/ContinuousHom.lean#L127-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/IntegralParts/BezoutHypotheses/ContinuousHom.lean#L127-L134

import Definitions.hex_5c.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_TranslInv
import Definitions.hex_73.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_BezoutHypotheses_Bez2
import Definitions.hex_6c.hex_b6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_NilpotentHypotheses_ContinuousLin
import Definitions.hex_7c.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_BezoutHypotheses_ContinuousHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Asm
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}

theorem PositivityTheory.RgUd.TP.Nil.Asm.suppU_of_H {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)} (η : (Sp k n → ℂ) →ₗ[ℂ] ℂ)
    (hH : ∀ U : Set (Sp k n), IsOpen U → (∀ p ∈ U, p.2 ≠ 0 ∧ p.1 ∉ ZN Z ∩ Bz Z) → Kills η U) :
    SuppU η ((ZN Z ∩ Bz Z) ×ˢ Set.univ) := by sorry
