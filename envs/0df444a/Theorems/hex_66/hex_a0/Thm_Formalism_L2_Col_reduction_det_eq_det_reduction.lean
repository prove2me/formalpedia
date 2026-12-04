-- Prove2me | Theorems.hex_66.hex_a0.Thm_Formalism_L2_Col_reduction_det_eq_det_reduction
-- name    : Formalism.L2.Col.reduction_det_eq_det_reduction
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:30:08.826173+00:00
-- url     : https://prove2.me/theorems/66a0f850-eabe-58dc-b24a-b8fc85c1fdd2
-- title:
--   Col: reduction det eq det reduction
-- statement:
--   The Col construction uses the reduction det eq det reduction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/StdBasisFlagSubmoduleOfBlockTriangular.lean#L642-L645
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/StdBasisFlagSubmoduleOfBlockTriangular.lean#L642-L645

import Definitions.hex_89.hex_bf.Def_Formalism_LocalToGlobal_Columns_ChainOneB
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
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

theorem Formalism.L2.Col.reduction_det_eq_det_reduction {t : ℕ} (F : Fin t → Fin t → E) (h : ∀ s s', IntAt P (F s s')) :
    redP P (Matrix.of F).det = (Matrix.of fun s s' => redP P (F s s')).det := by sorry
