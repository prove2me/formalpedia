-- Prove2me | Theorems.hex_53.hex_95.Thm_Formalism_L2_Col_ctl_fixCol_zero
-- name    : Formalism.L2.Col.ctl_fixCol_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T05:44:58.272267+00:00
-- url     : https://prove2.me/theorems/5395f907-450b-59d8-98b1-0e33b99e3a88
-- title:
--   Col: ctl fix Col zero
-- statement:
--   The Col construction uses the ctl fix Col zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTopLaw.lean#L281-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTopLaw.lean#L281-L285

import Definitions.hex_51.hex_75.Def_Formalism_LocalToGlobal_Columns_LastRowColLevSym
import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_c9.hex_43.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_SymLevEnt
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF
import Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
import Definitions.hex_77.hex_01.Def_Formalism_LocalToGlobal_Columns_ChainTopLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {κ : Type} [CommRing κ]

theorem Formalism.L2.Col.ctl_fixCol_zero {N' c : ℕ} {M : GL (Fin (N' + 1)) κ} (hM : M ∈ fixCol (N' + 1) κ c) (hc : N' = c) (p : Fin N') :
    (M : Matrix (Fin (N' + 1)) (Fin (N' + 1)) κ) (Fin.castSucc p) (Fin.last N') = 0 := by sorry
