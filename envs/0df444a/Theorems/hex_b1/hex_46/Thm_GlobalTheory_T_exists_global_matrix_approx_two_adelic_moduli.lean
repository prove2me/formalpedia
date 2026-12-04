-- Prove2me | Theorems.hex_b1.hex_46.Thm_GlobalTheory_T_exists_global_matrix_approx_two_adelic_moduli
-- name    : GlobalTheory.T.exists_global_matrix_approx_two_adelic_moduli
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:36:41.103414+00:00
-- url     : https://prove2.me/theorems/b1462a2f-277d-565a-ada6-a8cb4cdb6b70
-- title:
--   T: exists global matrix approx two adelic moduli
-- statement:
--   The T construction uses the exists global matrix approx two adelic moduli property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlobalMatrixApproxTwoAdelicModuliStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlobalMatrixApproxTwoAdelicModuliStatement.lean#L14-L15

import Mathlib
import Definitions.hex_68.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalMatrixApproxTwoAdelicModuli
import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_8f.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjSmulNeBot
import Definitions.hex_13.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalMatrixApproxTwoAdelicModuliStatement
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_global_matrix_approx_two_adelic_moduli : ∀ (D : D7) (𝔫 : Ideal (𝓞 D.host.E)), 𝔫 ≠ ⊥ → ∀ (a d : ℕ) (M : Matrix (Fin d) (Fin a) (AE D)) (m : ℕ), 0 < m → ∃ z : Matrix (Fin d) (Fin a) D.host.E, (∀ i l, ∃ y ∈ IhE D ⊤, (z.map (inc D) - M) i l = (m : AE D) * y) ∧ ∀ i l, (M - z.map (inc D)) i l ∈ hatId D 𝔫 := by sorry
