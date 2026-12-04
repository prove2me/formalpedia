-- Prove2me | Theorems.hex_a9.hex_79.Thm_Formalism_L2_Col_clX_fix_of_ent
-- name    : Formalism.L2.Col.clX_fix_of_ent
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:23:36.480521+00:00
-- url     : https://prove2.me/theorems/a9797594-bf93-524f-bd39-a101890dea1c
-- title:
--   Col: cl X fix of ent
-- statement:
--   The Col construction uses the cl X fix of ent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/XiFirstLawAllLevels.lean#L113-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/XiFirstLawAllLevels.lean#L113-L161

import Definitions.hex_c9.hex_b9.Def_Formalism_LocalToGlobal_Columns_ChainLawXiStmt
import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_a4.hex_cc.Def_Formalism_LocalToGlobal_Columns_BlockTriangularMulVecMemPartialFlag
import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Definitions.hex_59.hex_8e.Def_Formalism_LocalToGlobal_Columns_XiFirstLawAllLevels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {k : Type} [CommRing k]

theorem Formalism.L2.Col.clX_fix_of_ent {n c : ℕ} (φ : (Fin (n + c) → k) ≃ₗ[k] (Fin (n + c) → k)) (a : ℕ → ℕ → k)
    (h : ∀ l s, l < n + c → s < n + c → Loc.atN (φ (Loc.eN k (n + c) s)) l = if l < n ∧ s < n then a l s else if l = s then 1 else 0) :
    (∀ v (j : Fin c), φ v (Fin.natAdd n j) = v (Fin.natAdd n j)) ∧
    (∀ s, n ≤ s → φ (Loc.eN k (n + c) s) = Loc.eN k (n + c) s) ∧
    (∀ v (l : Fin n), φ v (Fin.castAdd c l) = ∑ m : Fin n, a l.1 m.1 * v (Fin.castAdd c m)) := by sorry
