-- Prove2me | Theorems.hex_b3.hex_8e.Thm_GlobalTheory_FockScal_cplxO_pm
-- name    : GlobalTheory.FockScal.cplxO_pm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T00:06:43.353559+00:00
-- url     : https://prove2.me/theorems/b38e0db4-0d12-5b59-aa02-e5d7a8d00f54
-- title:
--   Fock Scal: cplx O pm
-- statement:
--   The Fock Scal construction uses the cplx O pm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PureTensorFockUnitScaledBasisMonomial.lean#L62-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PureTensorFockUnitScaledBasisMonomial.lean#L62-L74

import Mathlib
import Definitions.hex_37.hex_53.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValLast
import Definitions.hex_9c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorMaximalCompactBasisSubstitut
import Definitions.hex_9b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PureTensorFockUnitScaledBasisMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
open GlobalTheory GlobalTheory.FockScal
open GlobalTheory.FockSubst

theorem GlobalTheory.FockScal.cplxO_pm {m n : ℕ} {s : Matrix (Fin n) (Fin n) ℂ} {t : Matrix (Fin m) (Fin m) ℂ} (hs : s = 1 ∨ s = -1)
    (ht : t = 1 ∨ t = -1) (a : Fin m) (j : Fin n) (u : Matrix (Fin m) (Fin n) ℂ) :
    cplxO s t u = ((if decide (s = 1 ↔ t = 1) then 1 else -1 : ℂ) * Complex.I) • u := by sorry
