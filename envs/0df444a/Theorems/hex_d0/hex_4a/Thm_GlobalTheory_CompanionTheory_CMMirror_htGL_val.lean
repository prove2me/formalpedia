-- Prove2me | Theorems.hex_d0.hex_4a.Thm_GlobalTheory_CompanionTheory_CMMirror_htGL_val
-- name    : GlobalTheory.CompanionTheory.CMMirror.htGL_val
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:17:59.683489+00:00
-- url     : https://prove2.me/theorems/d04a1994-7c39-5a74-8c2a-22921d4375cb
-- title:
--   CMMirror: ht GL val
-- statement:
--   The CMMirror construction uses the ht GL val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantMultiplierMirabolic.lean#L230-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantMultiplierMirabolic.lean#L230-L237

import Mathlib
import Definitions.hex_a5.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_DictInf
import Definitions.hex_bc.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantMultiplierMirabolic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CMMirror
open Matrix PositivityTheory.RgEis
open scoped NumberField.AdeleRing
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
variable {E R : Type} [Field E] [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
  [LocallyCompactSpace R] [SecondCountableTopology R] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.CMMirror.htGL_val (A : Ad E R) (hA : A.GoodL) (hB : BdetLaw) (hE : ExtLaw) [T2Space (GL ι R)] (s : Set ι)
    (p : GL ι R) (hp : p ∈ stab R s) : A.htGL s p = A.lg (bdet s p) := by sorry
