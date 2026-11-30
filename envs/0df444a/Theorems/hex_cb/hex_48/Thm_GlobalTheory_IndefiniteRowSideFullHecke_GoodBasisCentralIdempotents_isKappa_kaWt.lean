-- Prove2me | Theorems.hex_cb.hex_48.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GoodBasisCentralIdempotents_isKappa_kaWt
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.GoodBasisCentralIdempotents.isKappa_kaWt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:28:51.21882+00:00
-- url     : https://prove2.me/theorems/cb48d2a5-cb06-5cb1-9ea2-ae84990b874f
-- title:
--   Good Basis Central Idempotents: is Kappa ka Wt
-- statement:
--   The Good Basis Central Idempotents construction uses the is Kappa ka Wt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/CuspLatticeAnyLevel.lean#L121-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/CuspLatticeAnyLevel.lean#L121-L130

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_d5.hex_24.Def_Formalism_LocalToGlobal_ProjectiveLattices_BaseEmbeddingInclusion
import Definitions.hex_bc.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_GramCEqTranspose
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_6c.hex_b2.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_KaSmallNonpos
import Definitions.hex_7d.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspLatticeAnyLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.GoodBasisCentralIdempotents
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.IndefR.Arith
open scoped TensorProduct
variable {D : D7}

theorem GlobalTheory.IndefiniteRowSideFullHecke.GoodBasisCentralIdempotents.isKappa_kaWt (hK : DV.KapDef D) (hn : Even D.R.nV) {j : ℕ} (hj : InR D j) :
    IsKappa D j (DIV.Cons.kaWt D hK hn j) := by sorry
