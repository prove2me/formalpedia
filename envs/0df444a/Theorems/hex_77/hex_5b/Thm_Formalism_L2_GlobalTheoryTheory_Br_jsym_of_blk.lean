-- Prove2me | Theorems.hex_77.hex_5b.Thm_Formalism_L2_GlobalTheoryTheory_Br_jsym_of_blk
-- name    : Formalism.L2.GlobalTheoryTheory.Br.jsym_of_blk
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:01:34.195782+00:00
-- url     : https://prove2.me/theorems/775bfd85-7f16-5a80-a0de-ad4d9d93d3f9
-- title:
--   Br: jsym of blk
-- statement:
--   The Br construction uses the jsym of blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/InJSymRestrict.lean#L22-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/InJSymRestrict.lean#L22-L57

import Definitions.hex_d1.hex_69.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_CTExtUnitary
import Definitions.hex_3e.hex_5d.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_InJSymRestrict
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
open Formalism.BasicNotions Formalism.L2.Forms NumberField Formalism.UG Matrix
open scoped TensorProduct
open IsDedekindDomain

theorem Formalism.L2.GlobalTheoryTheory.Br.jsym_of_blk {κ : Type} [Field κ] {n N : ℕ} (hN : n + 1 = N) {k rS t : ℕ} (Mm : GL (Fin N) κ)
    (hMm : Mm ∈ JSymG κ N k rS t true) (R : Matrix (Fin n) (Fin n) κ)
    (hR : ∀ x y : Fin n, R x y = Mm.1 ⟨x, by omega⟩ ⟨y, by omega⟩) :
    ∃ M ∈ JSymG κ n k rS t false, M.1 = R := by sorry
