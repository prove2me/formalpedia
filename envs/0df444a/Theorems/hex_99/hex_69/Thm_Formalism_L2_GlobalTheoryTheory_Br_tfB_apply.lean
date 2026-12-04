-- Prove2me | Theorems.hex_99.hex_69.Thm_Formalism_L2_GlobalTheoryTheory_Br_tfB_apply
-- name    : Formalism.L2.GlobalTheoryTheory.Br.tfB_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:58:54.930641+00:00
-- url     : https://prove2.me/theorems/9969976b-57ea-5952-841b-1e12e3cedf9d
-- title:
--   Br: tf B apply
-- statement:
--   The Br construction uses the tf B apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/BlkFockLe.lean#L58-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/BlkFockLe.lean#L58-L58

import Definitions.hex_da.hex_f3.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NfAllBrTenLe
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_39.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_BlkFockLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open MvPolynomial Matrix
open scoped ComplexOrder
variable {σ : Type}

theorem Formalism.L2.GlobalTheoryTheory.Br.tfB_apply (f g : MvPolynomial σ ℂ) : tfB f g = Formalism.REAL.fockF f g := by sorry
