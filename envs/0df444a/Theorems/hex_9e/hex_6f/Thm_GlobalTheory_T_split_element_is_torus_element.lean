-- Prove2me | Theorems.hex_9e.hex_6f.Thm_GlobalTheory_T_split_element_is_torus_element
-- name    : GlobalTheory.T.split_element_is_torus_element
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T19:11:15.15731+00:00
-- url     : https://prove2.me/theorems/9e6f62cc-2ba4-5064-88df-dd2581cd5835
-- title:
--   T: split element is torus element
-- statement:
--   The T construction uses the split element is torus element property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitElementIsTorusElementStatement.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitElementIsTorusElementStatement.lean#L9-L11

import Mathlib
import Definitions.hex_3d.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitElementIsTorusElement
import Mathlib
import Definitions.hex_9f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIdTorusEltOne
import Definitions.hex_cc.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitElementIsTorusElementStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.StdPar GlobalTheory.IdTorus
open GlobalTheory.Doubling (absE conjUnit)
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.split_element_is_torus_element : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
    {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {X Y : Matrix (Fin n) (Fin r) E}, IsCMExt F E σ → IsHermND σ J → IsWittFrame σ J X Y → ∀ (S : Finset (Fin r)) (u : Fin r → ℝ) {a : GAd σ J}, IsSplitElt σ J X Y S u a → IsIdTorusElt σ J X Y (fun k => archUnit F E (stepSum S u k)) a := by sorry
