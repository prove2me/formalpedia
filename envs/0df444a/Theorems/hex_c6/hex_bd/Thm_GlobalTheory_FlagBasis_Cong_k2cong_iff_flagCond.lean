-- Prove2me | Theorems.hex_c6.hex_bd.Thm_GlobalTheory_FlagBasis_Cong_k2cong_iff_flagCond
-- name    : GlobalTheory.FlagBasis.Cong.k2cong_iff_flagCond
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:16:44.963665+00:00
-- url     : https://prove2.me/theorems/c6bded4f-19c7-5471-be87-dd5b23559a89
-- title:
--   Cong: k2cong iff flag Cond
-- statement:
--   The Cong construction uses the k2cong iff flag Cond property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LevelCongruenceIffFlagConditions.lean#L155-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LevelCongruenceIffFlagConditions.lean#L155-L246

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_30.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelCongruenceIffFlagConditions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV GlobalTheory.FlagBasis
open scoped TensorProduct
open GlobalTheory GlobalTheory.FlagBasis GlobalTheory.FlagBasis.Cong

theorem GlobalTheory.FlagBasis.Cong.k2cong_iff_flagCond (I : AutInst) (g : ℕ) {ρ k : ℕ} (e0 f0 : Fin ρ → VA I) (z0 : VA I) (bw bwd : Fin k → VA I)
    (ew : I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F) (hR : IsRefFrame I g e0 f0 z0 bw bwd ew) (hn : I.n = 2 * ρ + k + 1)
    (β : GL (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)) (hβ : IsLiftFrame I g (flagVec e0 f0 z0 bw bwd) β)
    (x : I.Gf) (hx : (x : GL (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)) ∈ St β) :
    K2cong I g e0 z0 bw x ↔ FlagCond (ZMod' I g) ρ k ew (matIn I β x) := by sorry
