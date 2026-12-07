-- Prove2me | Theorems.hex_b9.hex_4e.Thm_GlobalTheory_LowForm_chr_base_six
-- name    : GlobalTheory.LowForm.chr_base_six
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:48:13.75165+00:00
-- url     : https://prove2.me/theorems/b94e456f-cb5a-59a6-9f3d-d20ee72bf28c
-- title:
--   Low Form: chr base six
-- statement:
--   The Low Form construction uses the chr base six property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalLiftLowerBoundOffBasePlace.lean#L76-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalLiftLowerBoundOffBasePlace.lean#L76-L90

import Mathlib
import Definitions.hex_38.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowFormOfEmb
import Definitions.hex_c5.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalDegreeUpperC
import Definitions.hex_7f.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RealisedChainTorusEq
import Definitions.hex_ca.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalLevelEigenpartsAndConjugateCharactersStatement
import Definitions.hex_e1.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalLiftLowerBoundOffBasePlace
import Theorems.hex_a2.hex_66.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpUniqLoc_triv
import Theorems.hex_1e.hex_df.Thm_GlobalTheory_TrivSubscheme_TrivOver_triv
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module MeasureTheory Matrix
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links
open Formalism.IndefR.Cx Formalism.IndefR.FWT Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.MainNotions.StandardLattice Formalism.IndefR.Mult
open GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies GlobalTheory.FormTies GlobalTheory.BigOn
open GlobalTheory.LiftLower GlobalTheory.IndefiniteRowSideFullHecke.WeilGramSignature GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.Survey.LevelVectorSizeBounds
open scoped InnerProductSpace Matrix TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LowForm
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
open Classical

theorem GlobalTheory.LowForm.chr_base_six {F : Face D A} (h : GlobalTheory.Hk3.Core R F) (i : Fin D.R.m) (t : T) :
    chrOf (Vc D i) (R.βV i) (datV i R.Pg (R.Q t) R.triv
      (fun PP => if PP ∈ R.Pg then (R.chi ((i : ℕ) + 1) PP)⁻¹ else R.xiR t PP)) = (levEnv _ (R.βV i) (R.datVt i t)).χ := by sorry
