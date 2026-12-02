-- Prove2me | Theorems.hex_99.hex_84.Thm_Formalism_L2_DIV_nd_mem_dual
-- name    : Formalism.L2.DIV.nd_mem_dual
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T17:12:40.509786+00:00
-- url     : https://prove2.me/theorems/9984ba73-f570-5273-b8a2-68ec93b56949
-- title:
--   DIV: nd mem dual
-- statement:
--   The DIV construction uses the nd mem dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/NabDual.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/NabDual.lean#L26-L29

import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_d0.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefModX
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
import Definitions.hex_91.hex_c4.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NabDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K : Type} [Field K] [NumberField K] [StarRing K] {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.DIV.nd_mem_dual {lam : ι → DomWeight n} (h : VV K lam →ₗ⋆[K] VV K lam →ₗ[K] K) (L : Submodule (𝓞 K) (VV K lam)) (x : VV K lam) :
    x ∈ Formalism.HermitianLatticesTheory.dual h L ↔ ∀ y ∈ L, h y x ∈ (1 : Submodule (𝓞 K) K) := by sorry
