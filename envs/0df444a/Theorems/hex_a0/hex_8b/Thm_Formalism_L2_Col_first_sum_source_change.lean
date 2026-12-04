-- Prove2me | Theorems.hex_a0.hex_8b.Thm_Formalism_L2_Col_first_sum_source_change
-- name    : Formalism.L2.Col.first_sum_source_change
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:23:33.199096+00:00
-- url     : https://prove2.me/theorems/a08b49fe-1f27-504f-a714-0a9f2ee125df
-- title:
--   Col: first sum source change
-- statement:
--   The Col construction uses the first sum source change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/XiFirstLawAllLevels.lean#L83-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/XiFirstLawAllLevels.lean#L83-L90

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem Formalism.L2.Col.first_sum_source_change {K : Type} [Field K] {n' c' n c : ℕ} (psi : E → K) (vals : Finset E) (wt : K) (Φ : Loc.SF E K (n' + c') (n + c))
    (y : HomE E n' n) (κ : Sp E n' ≃ₗ[E] Sp E n') :
    Loc.E1 (n' := n') (c' := c') (n := n) (c := c) psi vals wt Φ (y ∘ₗ κ.toLinearMap) =
      Loc.E1 (n' := n') (c' := c') (n := n) (c := c) psi vals wt (fun x => Φ (x ∘ₗ (clL_ext c' κ).toLinearMap)) y := by sorry
