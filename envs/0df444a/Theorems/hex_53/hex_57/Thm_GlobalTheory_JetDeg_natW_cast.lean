-- Prove2me | Theorems.hex_53.hex_57.Thm_GlobalTheory_JetDeg_natW_cast
-- name    : GlobalTheory.JetDeg.natW_cast
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:54:05.203962+00:00
-- url     : https://prove2.me/theorems/53578217-57e8-52b2-b51d-0e86557280c6
-- title:
--   Jet Deg: nat W cast
-- statement:
--   The Jet Deg construction uses the nat W cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SubDSharpInDeg.lean#L103-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SubDSharpInDeg.lean#L103-L109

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
variable [Fintype ι]

theorem GlobalTheory.JetDeg.natW_cast (lam : DomWeight a) (i : Fin a) : (lam.natW i : ℤ) = lam.w i - lam.detShift := by sorry
