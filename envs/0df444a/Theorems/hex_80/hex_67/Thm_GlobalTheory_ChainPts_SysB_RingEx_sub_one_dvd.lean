-- Prove2me | Theorems.hex_80.hex_67.Thm_GlobalTheory_ChainPts_SysB_RingEx_sub_one_dvd
-- name    : GlobalTheory.ChainPts.SysB.RingEx.sub_one_dvd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T00:43:25.586006+00:00
-- url     : https://prove2.me/theorems/806720c3-ff8e-58b3-b66e-c238a2b94749
-- title:
--   Ring Ex: sub one dvd
-- statement:
--   The Ring Ex construction uses the sub one dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyRChainOfIsUnit.lean#L128-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyRChainOfIsUnit.lean#L128-L137

import Mathlib
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
import Definitions.hex_77.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBaseChangeFiniteProjectiveReflexive
import Definitions.hex_90.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCycPerfd
import Definitions.hex_9b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankDualAndRangeDualMapBaseChange
import Definitions.hex_f2.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyRChainOfIsUnit
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct
open scoped Pointwise ChangeOfRings
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.SysB GlobalTheory.ChainPts.SysB.RingEx
open GlobalTheory.PDivGroup GlobalTheory.RingChain GlobalTheory.PerfdLat GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published

theorem GlobalTheory.ChainPts.SysB.RingEx.sub_one_dvd {A : Type} [CommRing A] [IsDomain A] {p : ℕ} [Fact p.Prime] {ζ : ℕ → A}
    (h1 : IsPrimitiveRoot (ζ 1) (p ^ 1)) (hs : ∀ n, ζ (n + 1) ^ p = ζ n) (n : ℕ) : ζ (n + 1) - 1 ∣ (p : A) := by sorry
