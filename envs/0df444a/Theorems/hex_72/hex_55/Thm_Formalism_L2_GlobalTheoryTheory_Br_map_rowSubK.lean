-- Prove2me | Theorems.hex_72.hex_55.Thm_Formalism_L2_GlobalTheoryTheory_Br_map_rowSubK
-- name    : Formalism.L2.GlobalTheoryTheory.Br.map_rowSubK
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T19:18:00.369997+00:00
-- url     : https://prove2.me/theorems/7255cdab-ac74-52ef-b005-929a1265c908
-- title:
--   Br: map row Sub K
-- statement:
--   The Br construction uses the map row Sub K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/NormOneOfPow.lean#L22-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/NormOneOfPow.lean#L22-L31

import Definitions.hex_39.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_BlkFockLe
import Definitions.hex_98.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NfAllSmulReB
import Definitions.hex_fc.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NormOneOfPow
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
open MvPolynomial Formalism.BasicNotions Formalism.L2.Forms
variable {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.Br.map_rowSubK {R S : Type} [CommRing R] [CommRing S] (j : R →+* S) (o : ι → Matrix (Fin n) (Fin n) R)
    (P : MvPolynomial (ι × Fin n × Fin n) R) :
    map j (rowSubK o P) = rowSubK (fun τ => (o τ).map j) (map j P) := by sorry
