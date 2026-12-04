-- Prove2me | Theorems.hex_99.hex_52.Thm_Formalism_MainNotions_DIV_Proofs_ScaledLatticeNorms_level
-- name    : Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms.level
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:35:40.748371+00:00
-- url     : https://prove2.me/theorems/9952a8c0-4ef2-5d93-b2f4-d32d1933803c
-- title:
--   Scaled Lattice Norms: level
-- statement:
--   The Scaled Lattice Norms construction uses the level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/FamilyStatementOfScaledLemmas.lean#L185-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/FamilyStatementOfScaledLemmas.lean#L185-L245

import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_4e.hex_2e.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_ClosedPartStatementHolds
import Definitions.hex_03.hex_d0.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_FamilyStatementOfScaledLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms
variable {K : Type} [Field K] [NumberField K] [StarRing K] [NumberField.IsTotallyComplex K]

theorem Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms.level (A RP : HLat K) (hAX : ∀ v, IsUnit (A.X v).det) (hAL : A.L.FG)
    (hRX : ∀ v, IsUnit (RP.X v).det) (e : Module.End K A.V) (j : RP.V →ₗ[K] A.V)
    (hj : Function.Injective j) (hrange : LinearMap.range j = LinearMap.range e)
    (hjL : ∀ x ∈ RP.L, j x ∈ A.L) (n : ℕ) (hn0 : n ≠ 0)
    (hn : ∀ y ∈ cutE A e A.L, ∃ x ∈ RP.L, j x = ((n : ℕ) : K) • y)
    (c : ℝ) (hc1 : 1 ≤ c)
    (hcn : ∀ v x, Formalism.HermitianLatticesTheory.normAt A.b A.X v (j x) ^ 2 = c * Formalism.HermitianLatticesTheory.normAt RP.b RP.X v x ^ 2)
    (hcut : cutE A e A.L ≠ ⊥) :
    RP.L.FG ∧ RP.L ≠ ⊥ ∧ Formalism.HN.rkK RP.L = Formalism.HN.rkK (cutE A e A.L) ∧
    RP.muMax ≤ Formalism.HN.muMaxDef A.b A.X (cutE A e A.L) + Real.log c ∧
    Formalism.HN.muMaxDef A.b A.X (cutE A e A.L) ≤ RP.muMax + 2 * Real.log n - Real.log c ∧
    Formalism.HN.muDef A.b A.X (cutE A e A.L) - 2 * Real.log n + Real.log c ≤ RP.mu ∧
    RP.mu ≤ Formalism.HN.muDef A.b A.X (cutE A e A.L) + Real.log c := by sorry
