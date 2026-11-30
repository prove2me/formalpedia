-- Prove2me | Theorems.hex_d0.hex_be.Thm_GlobalTheory_TameIwahori_PermCell_exists_isIwVec_fst
-- name    : GlobalTheory.TameIwahori.PermCell.exists_isIwVec_fst
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:54:36.752274+00:00
-- url     : https://prove2.me/theorems/d0bee3a5-d45c-5773-9bc0-5a920ec118de
-- title:
--   Perm Cell: exists is Iw Vec fst
-- statement:
--   The Perm Cell construction uses the exists is Iw Vec fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TameIwahoriVectorTwoBlockProductPermValueFirst.lean#L78-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TameIwahoriVectorTwoBlockProductPermValueFirst.lean#L78-L260

import Mathlib
import Definitions.hex_9b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIwVecTrivial
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_25.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyInv
import Definitions.hex_03.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TameIwahoriVectorTwoBlockProductPermValueFirst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead GlobalTheory.ThetaGL GlobalTheory.TameIwahori ValuativeRel Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.TameIwahori GlobalTheory.TameIwahori.PermCell

theorem GlobalTheory.TameIwahori.PermCell.exists_isIwVec_fst : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (r t : ℕ) (θ : Fin (r + t) → kˣ →* ℂˣ) (V : Type) [AddCommGroup V]
    [Module ℂ V] (W : Type) [AddCommGroup W] [Module ℂ W] (σ₁ : Representation ℂ (GL (Fin r) k) V)
    (σ₂ : Representation ℂ (GL (Fin t) k) W) (f : _) (w : Equiv.Perm (Fin (r + t))),
    IsIwVec θ (prod₂ σ₁ σ₂) f → f.1.1 (GlobalTheory.Parabolic.permGL k w) ≠ 0 →
    ∃ (s : Equiv.Perm (Fin r)) (y : V), y ≠ 0 ∧
      IsIwVec (fun i => θ (w.symm (Fin.castAdd t (s i)))) σ₁ y := by sorry
