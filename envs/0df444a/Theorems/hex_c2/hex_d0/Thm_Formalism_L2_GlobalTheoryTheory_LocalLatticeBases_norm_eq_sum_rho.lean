-- Prove2me | Theorems.hex_c2.hex_d0.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_norm_eq_sum_rho
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.norm_eq_sum_rho
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T17:22:50.194746+00:00
-- url     : https://prove2.me/theorems/c2d06d37-6107-501a-b68d-49fcc108315f
-- title:
--   Local Lattice Bases: norm eq sum rho
-- statement:
--   The Local Lattice Bases construction uses the norm eq sum rho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/RamifiedRankEqFinrank.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/RamifiedRankEqFinrank.lean#L36-L40

import Definitions.hex_d2.hex_21.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_Statement
import Definitions.hex_44.hex_5f.Def_Formalism_LogVandermondeBounds_LogVandermondeProofs_MulSingleMulApplySelf
import Definitions.hex_17.hex_91.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedRankEqFinrank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions
variable {R : Ranks} {ι : Type} [Fintype ι] {hc : ι → HCParam R} {C : ColumnChain R ι hc}
attribute [instance] FreeRankModel.grp FreeRankModel.finH FreeRankModel.finX FreeRankModel.act
variable (A : ColumnsAtT R C)

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.norm_eq_sum_rho (v : A.vT) (φ : A.Mu0) :
    A.Nm v (φ : C.cls 0 → C.Y 0 → ℂ) =
      ((∑ a : (A.Fv v)ˣ, (⟨A.rhoT v a φ, rho_mem_forms A v a φ⟩ : A.Mu0)) : A.Mu0) := by sorry
