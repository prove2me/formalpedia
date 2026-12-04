-- Prove2me | Theorems.hex_54.hex_03.Thm_GlobalTheory_T_infIdele_neg_one_not_mem_closure_principal_identityComponent
-- name    : GlobalTheory.T.infIdele_neg_one_not_mem_closure_principal_identityComponent
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:35:53.14251+00:00
-- url     : https://prove2.me/theorems/5403c845-bc51-5dd2-a54a-f10bee9ddd19
-- title:
--   T: inf Idele neg one not mem closure principal identity Component
-- statement:
--   The T construction uses the inf Idele neg one not mem closure principal identity Component property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/InfIdeleNegOneNotMemClosurePrincipalIdentityCompStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/InfIdeleNegOneNotMemClosurePrincipalIdentityCompStatement.lean#L9-L10

import Mathlib
import Definitions.hex_41.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InfIdeleNegOneNotMemClosurePrincipalIdentityComp
import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_21.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemConnectedComponentOfOneOfPos
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_fa.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InfIdeleNegOneNotMemClosurePrincipalIdentityCompStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.infIdele_neg_one_not_mem_closure_principal_identityComponent : ∀ (E : Type) [Field E] [NumberField E] (w : InfinitePlace E), w.IsReal → ReciprocityTheory.Neutral.Bridge.HCFR.infIdele E w (-1) ∉ ((diagUnits E).range ⊔ infConn E).topologicalClosure := by sorry
