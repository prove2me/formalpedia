-- Prove2me | Theorems.hex_db.hex_5c.Thm_GlobalTheory_LowRow_lamLow_of_weak
-- name    : GlobalTheory.LowRow.lamLow_of_weak
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:27:20.40949+00:00
-- url     : https://prove2.me/theorems/db5c1457-7397-5410-a7d3-8f34be1a088b
-- title:
--   Low Row: lam Low of weak
-- statement:
--   The Low Row construction uses the lam Low of weak property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftEigenvalueLowerBoundOfWeakCharacterisation.lean#L20-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftEigenvalueLowerBoundOfWeakCharacterisation.lean#L20-L40

import Mathlib
import Definitions.hex_c5.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalDegreeUpperC
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_7f.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RealisedChainTorusEq
import Definitions.hex_76.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPartBaseLinksOfPrimitiveRowsStatement
import Definitions.hex_e9.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogLiftEigenvalueLowerBoundOtherPlacesStatement
import Definitions.hex_3a.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftAdjointEigenvalueLowerBoundBaseEmbeddingStatement
import Definitions.hex_04.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalLiftLowerBoundOffBasePlaceStatement
import Definitions.hex_82.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogLiftEigenvalueLowerBoundBasePlaceStatement
import Definitions.hex_f2.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftEigenvalueLowerBoundOfWeakCharacterisation
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar GlobalTheory.LiftRows GlobalTheory.LowRow
open Formalism.IndefR.Cx GlobalTheory.BigOn
open GlobalTheory GlobalTheory.LowRow

theorem GlobalTheory.LowRow.lamLow_of_weak : ConjRatLift5 → ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T0 : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T0 D.R.m} (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat3 D A3 T.Q.c.F) (F : Face3 D A3) (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.toRealDat.MW i σ).Vec) (O : ∀ i, OMDat T.toCore R.toRealDat i Unit (fun _ => A3.A.μ0)) (s : ℕ) (b C CH : ℝ), A3.fam3.Ok3 s → A3.fam3.TypesSep3 → R.WeakCharacterisation F → R.toRealDat.ExAt → PrimRows3 R F → (∀ i, R.phs i = 1) → IsStdChar D R.ψ (-1) → ∀ fw : FWTie T R.toRealDat κ v₀, BarTie fw → IoExt R.toRealDat → (∀ i, OMPins T R.toRealDat κ v₀ O i) → (∀ i, OneMapRow0 T R.toRealDat κ v₀ O i) → (∀ i, R.toRealDat.LUnif → PhaseTie T R.toRealDat κ v₀ O (fun i => cj (twAt D.what₂.embLL A3.A.v0) (R.phs i)) i) → (∀ j, Sizes D j b) → (∀ j, (F.Zsc (R.toCx3 F).zs).l6m j ≤ lowB D j b) → (∀ j, (R.num F C CH).l6 j ≤ (F.Zsc (R.toCx3 F).zs).l6m j) → AdelC R.toRealDat F.lv2 → PrimeToHost R.toRealDat A3.A.μ0 → ((R.toCx3 F).data F.cr true).L6 (R.num F C CH) := by sorry
