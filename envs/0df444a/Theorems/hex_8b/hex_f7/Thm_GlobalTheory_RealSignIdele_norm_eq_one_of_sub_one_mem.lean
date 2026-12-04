-- Prove2me | Theorems.hex_8b.hex_f7.Thm_GlobalTheory_RealSignIdele_norm_eq_one_of_sub_one_mem
-- name    : GlobalTheory.RealSignIdele.norm_eq_one_of_sub_one_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:28:23.813508+00:00
-- url     : https://prove2.me/theorems/8bf7cc89-12ea-596b-87b6-2c1109a118c9
-- title:
--   Real Sign Idele: norm eq one of sub one mem
-- statement:
--   The Real Sign Idele construction uses the norm eq one of sub one mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/InfIdeleNegOneNotMemClosurePrincipalIdentityComp.lean#L30-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/InfIdeleNegOneNotMemClosurePrincipalIdentityComp.lean#L30-L51

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_21.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemConnectedComponentOfOneOfPos
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_41.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InfIdeleNegOneNotMemClosurePrincipalIdentityComp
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

theorem GlobalTheory.RealSignIdele.norm_eq_one_of_sub_one_mem {a : 𝓞 E} (ha : IsUnit a) (h3 : a - 1 ∈ Ideal.span {(3 : 𝓞 E)}) :
    Algebra.norm ℤ a = 1 := by sorry
