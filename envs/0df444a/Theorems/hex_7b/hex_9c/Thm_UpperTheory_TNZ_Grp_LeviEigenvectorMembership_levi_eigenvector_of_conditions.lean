-- Prove2me | Theorems.hex_7b.hex_9c.Thm_UpperTheory_TNZ_Grp_LeviEigenvectorMembership_levi_eigenvector_of_conditions
-- name    : UpperTheory.TNZ.Grp.LeviEigenvectorMembership.levi_eigenvector_of_conditions
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T10:30:24.95761+00:00
-- url     : https://prove2.me/theorems/7b9cfd30-2a00-50ae-bec0-a48ab7987485
-- title:
--   Levi Eigenvector Membership: levi eigenvector of conditions
-- statement:
--   The Levi Eigenvector Membership construction uses the levi eigenvector of conditions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/LeviEigenvectorMembership.lean#L26-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/LeviEigenvectorMembership.lean#L26-L57

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_2c.hex_98.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_LeviEigenvectorMembership
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp UpperTheory.TNZ.Grp.LeviEigenvectorMembership
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} (G : Grp k n)

theorem UpperTheory.TNZ.Grp.LeviEigenvectorMembership.levi_eigenvector_of_conditions (hcb : CompactConductorBasicProp (k := k)) (hccB : CompactConductorBoundProp G) (hΔU : ModulusOnUnitsProp G) (hΔM : ModulusMultiplicativeProp G)
    (hJone : JacquetOneProp G) (hJmul : JacquetMultiplicativeProp G) (hJinv : JacquetInverseProp G) (hlM : LambdaMultiplicativeProp G)
    (hlB : LambdaBasicProp G) (hKC : CompactOpenKernelProp G) :
    G.v0 ∈ G.V0sp ∧ G.v0 ≠ 0 ∧ ∀ j : ↥(KO k (Fin n)), (j : GL (Fin n) k) ∈ G.JSet →
      Rreg (k := k) (n := n) j G.v0 = G.lam j • G.v0 := by sorry
