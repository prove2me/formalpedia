-- Prove2me | Theorems.hex_b9.hex_1a.Thm_Formalism_L2_Col_clPsi_joinCol
-- name    : Formalism.L2.Col.clPsi_joinCol
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:37:56.022019+00:00
-- url     : https://prove2.me/theorems/b91ac4fa-48b3-575d-95c3-e37fd1c46ca7
-- title:
--   Col: cl Psi join Col
-- statement:
--   The Col construction uses the cl Psi join Col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPsi.lean#L36-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPsi.lean#L36-L43

import Definitions.hex_f8.hex_86.Def_Formalism_LocalToGlobal_Columns_ChainLawXi
import Definitions.hex_dc.hex_b5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhi
import Definitions.hex_e2.hex_ce.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiPf
import Definitions.hex_11.hex_13.Def_Formalism_LocalToGlobal_Columns_ChainLawPsi
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm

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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.Col.clPsi_joinCol {n' c' n c : ℕ} (κ₀ : Sp E n' ≃ₗ[E] Sp E n') (κ : Sp E n ≃ₗ[E] Sp E n) (x₀ : HomE E n' n) (y' : Sp E n) :
    joinCol (c' := c') (c := c) (κ.symm.toLinearMap ∘ₗ x₀ ∘ₗ κ₀.toLinearMap) (κ.symm y') =
      (clL_ext c κ.symm).toLinearMap ∘ₗ joinCol (c' := c') (c := c) x₀ y' ∘ₗ (clL_ext c' κ₀).toLinearMap := by sorry
