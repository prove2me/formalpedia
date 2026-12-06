-- Prove2me | Theorems.hex_d7.hex_c2.Thm_GlobalTheory_CompanionTheory_FinFamAssembly_cov_of_cover
-- name    : GlobalTheory.CompanionTheory.FinFamAssembly.cov_of_cover
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:24:41.171073+00:00
-- url     : https://prove2.me/theorems/d7c2c890-b9ef-55a6-be40-81f30812a9e0
-- title:
--   Fin Fam Assembly: cov of cover
-- statement:
--   The Fin Fam Assembly construction uses the cov of cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ShapeMemBounded.lean#L37-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ShapeMemBounded.lean#L37-L49

import Mathlib
import Definitions.hex_57.hex_15.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_FinCut
import Definitions.hex_93.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShapeMemBounded
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.One PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.F.F5
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinFamAssembly
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.CompanionTheory.FinFamAssembly.cov_of_cover {S : Set (Pre E n)} {ι : Type*} [Finite ι] (A : ι → Set (Pre E n))
    (hA : ∀ a, Cov (A a)) (hS : ∀ D ∈ S, ∃ a, D ∈ A a) : Cov S := by sorry
