-- Prove2me | Theorems.hex_6b.hex_f4.Thm_GlobalTheory_JetDeg_subD_hom
-- name    : GlobalTheory.JetDeg.subD_hom
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:54:24.111203+00:00
-- url     : https://prove2.me/theorems/6bf403ad-5109-5151-82f4-ffae0833b70d
-- title:
--   Jet Deg: sub D hom
-- statement:
--   The Jet Deg construction uses the sub D hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SubDSharpInDeg.lean#L62-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SubDSharpInDeg.lean#L62-L71

import Mathlib
import Definitions.hex_d1.hex_da.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SubstitutionAdjoint
import Definitions.hex_46.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SubDSharpInDeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.SubstitutionAdjoint
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.JetDeg
variable {K : Type} [Field K] {ι : Type} [DecidableEq ι] {a b : ℕ}

theorem GlobalTheory.JetDeg.subD_hom (τ : ι) {P : Pol K ι a} {d : ℕ} (hP : IsWeightedHomogeneous (posW a τ) P d) :
    IsWeightedHomogeneous (derW a b τ) (subD K ι a b P) d := by sorry
