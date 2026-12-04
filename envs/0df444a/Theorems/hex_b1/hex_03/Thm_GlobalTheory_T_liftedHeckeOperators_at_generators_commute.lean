-- Prove2me | Theorems.hex_b1.hex_03.Thm_GlobalTheory_T_liftedHeckeOperators_at_generators_commute
-- name    : GlobalTheory.T.liftedHeckeOperators_at_generators_commute
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:48:43.220068+00:00
-- url     : https://prove2.me/theorems/b1039b63-7410-5baf-a07a-3e650c9a767d
-- title:
--   T: lifted Hecke Operators at generators commute
-- statement:
--   The T construction uses the lifted Hecke Operators at generators commute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LiftedHeckeOperatorsAtGeneratorsCommuteStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LiftedHeckeOperatorsAtGeneratorsCommuteStatement.lean#L8-L9

import Mathlib
import Definitions.hex_e4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftedHeckeOperatorsAtGeneratorsCommute
import Definitions.hex_c4.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitsLiftSpec
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_d7.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftedHeckeOperatorsAtGeneratorsCommuteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open Formalism.L2.Fam.NPC Formalism.L2.Fam.NPC.BaseC GlobalTheory.HeckeLocN
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.liftedHeckeOperators_at_generators_commute : ∀ (D : D7) (M : MtFam D) (C : NChoice D) (hR : HeckeLift0 (mt0 M) C.Q), HeckeStdPlain → GenHyp M C.Q → (∀ v : PlE D.host, IsSplitPl D.host v → ∃ (s : SplitPlace D.host.E) (ϖ : s.v.adicCompletion (maximalRealSubfield D.host.E)), IsConjPl D.host v s.w ∧ IsUnif D.host.E s.v ϖ) → (∀ j w v k v' k', Commute (hLC (mt0 M) C.Q hR j w v k) (hLC (mt0 M) C.Q hR j w v' k')) := by sorry
