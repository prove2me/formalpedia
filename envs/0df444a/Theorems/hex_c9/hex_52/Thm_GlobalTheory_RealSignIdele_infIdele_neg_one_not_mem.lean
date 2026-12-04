-- Prove2me | Theorems.hex_c9.hex_52.Thm_GlobalTheory_RealSignIdele_infIdele_neg_one_not_mem
-- name    : GlobalTheory.RealSignIdele.infIdele_neg_one_not_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:28:38.604489+00:00
-- url     : https://prove2.me/theorems/c952a255-8079-5018-b512-e996694efda4
-- title:
--   Real Sign Idele: inf Idele neg one not mem
-- statement:
--   The Real Sign Idele construction uses the inf Idele neg one not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/InfIdeleNegOneNotMemClosurePrincipalIdentityComp.lean#L115-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/InfIdeleNegOneNotMemClosurePrincipalIdentityComp.lean#L115-L177

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_21.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemConnectedComponentOfOneOfPos
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_41.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InfIdeleNegOneNotMemClosurePrincipalIdentityComp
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
noncomputable section
open GlobalTheory GlobalTheory.RealSignIdele
variable {E : Type} [Field E] [NumberField E]
open GlobalTheory.RayFromArtin GlobalTheory.Mem.LocTriv

theorem GlobalTheory.RealSignIdele.infIdele_neg_one_not_mem :
    ∀ (E : Type) [Field E] [NumberField E] (w : InfinitePlace E), w.IsReal →
      ReciprocityTheory.Neutral.Bridge.HCFR.infIdele E w (-1) ∉ ((diagUnits E).range ⊔ infConn E).topologicalClosure := by sorry
