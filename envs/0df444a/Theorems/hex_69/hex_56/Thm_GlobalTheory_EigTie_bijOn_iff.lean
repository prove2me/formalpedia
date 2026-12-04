-- Prove2me | Theorems.hex_69.hex_56.Thm_GlobalTheory_EigTie_bijOn_iff
-- name    : GlobalTheory.EigTie.bijOn_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:40:05.449744+00:00
-- url     : https://prove2.me/theorems/69560a22-9734-5b5e-bf24-7bd848727f48
-- title:
--   Eig Tie: bij On iff
-- statement:
--   The Eig Tie construction uses the bij On iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/GoodIdempotentFixesMemGoodTypeSpace.lean#L80-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/GoodIdempotentFixesMemGoodTypeSpace.lean#L80-L101

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CharpolySmulOfProd
import Definitions.hex_ed.hex_89.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TripleAtt
import Definitions.hex_8f.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WdOfMono0L
import Definitions.hex_30.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_Eps0UnramFrob
import Definitions.hex_61.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicEmbeddingsConjugate
import Definitions.hex_52.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EmbeddingIntegralContinuous
import Definitions.hex_2a.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmallIdealNeBot
import Definitions.hex_95.hex_a3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GoodIdempotentFixesMemGoodTypeSpace
import Theorems.hex_32.hex_95.Thm_GlobalTheory_GalChar_IsGal_side
import Theorems.hex_cc.hex_98.Thm_GlobalTheory_Triple_IsChars_chiS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EigTie
open NumberField IsDedekindDomain Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open Formalism.MainNotions.IntegralHeckeForms (HkIdx V0 Fm0 eG Eigsp)
open Formalism.MainNotions.BlochKatoReduction.Gen (goodE Tmat eps0 chiS)
open Formalism.L2.Host (HChar CharFrame embLL0)
open GlobalTheory.Triple (Reading embSide muBase heckeVal IsParam IsResidual FbAt jIdx)
open GlobalTheory.TripleGal (HkFrob)
open GlobalTheory.HeightCounting (RowSide)
open GlobalTheory.IndefiniteRowSideFullHecke.RayClassPrimeCounting (IsGaloisRepOf Zbar GalE OnW)
open scoped TensorProduct
variable {D : D7}
variable {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} (Y : NExp D.R D.host D.what₂ D.LL0 N X)
variable {Y} {i : X.Tw} {j : ℕ} {b : Bool}

theorem GlobalTheory.EigTie.bijOn_iff : Set.BijOn (sysOf (X := X) (i := i)) Set.univ (eigSet Y i) ↔
    (∀ s s' : X.Sig i, X.jS i s = X.jS i s' → X.side i s = X.side i s' →
      (∀ k P, HkIdx i k P → X.hEig i s k P = X.hEig i s' k P) → s = s') ∧
    (∀ s : X.Sig i, IsEigSys Y i (X.jS i s) (X.side i s) (sigEv s)) ∧
    ∀ j ∈ Finset.Icc 1 D.R.m, ∀ b ev, IsEigSys Y i j b ev →
      ∃ s : X.Sig i, X.jS i s = j ∧ X.side i s = b ∧ ∀ k P, HkIdx i k P → sigEv s k P = ev k P := by sorry
