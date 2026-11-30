-- Prove2me | Theorems.hex_5c.hex_7c.Thm_GlobalTheory_NoLocalInvariants_det_scaled_sub_one_ne_zero
-- name    : GlobalTheory.NoLocalInvariants.det_scaled_sub_one_ne_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:09:46.221119+00:00
-- url     : https://prove2.me/theorems/5c7c7884-4b5a-408d-a447-13019c4b7f09
-- title:
--   No Local Invariants: det scaled sub one ne zero
-- statement:
--   The No Local Invariants construction uses the det scaled sub one ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NoInvAtTypePrimes.lean#L49-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NoInvAtTypePrimes.lean#L49-L65

import Mathlib
import Definitions.hex_ed.hex_89.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TripleAtt
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_30.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_Eps0UnramFrob
import Definitions.hex_11.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoInvAtTypePrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.TripleGal Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.NoLocalInvariants
variable {R : Type} [CommRing R] [IsDomain R] {n : Type} [Fintype n] [DecidableEq n]
omit [IsDomain R]

theorem GlobalTheory.NoLocalInvariants.det_scaled_sub_one_ne_zero [IsLocalRing R] (P : Matrix n n R) (c : Rˣ)
    (h : (P.map (IsLocalRing.residue R) - (IsLocalRing.residue R (c : R)) • (1 : Matrix n n _)).det ≠ 0) :
    ((((c⁻¹ : Rˣ) : R) • P) - 1).det ≠ 0 := by sorry
