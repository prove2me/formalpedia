-- Prove2me | Theorems.hex_77.hex_42.Thm_GlobalTheory_TorsionAbscissa_norm_abscissa_le
-- name    : GlobalTheory.TorsionAbscissa.norm_abscissa_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:03:46.456714+00:00
-- url     : https://prove2.me/theorems/77421f96-14eb-5b3b-b1bb-70e5852f774d
-- title:
--   Torsion Abscissa: norm abscissa le
-- statement:
--   The Torsion Abscissa construction uses the norm abscissa le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TorsionPointPadicAbscissaNormLeOne.lean#L179-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TorsionPointPadicAbscissaNormLeOne.lean#L179-L265

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_d7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Cval
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicData
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_88.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeierstrassPTorsionIntegralAndDistinctMod
import Definitions.hex_69.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionPointPadicAbscissaNormLeOne
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.TorsionAbscissa

theorem GlobalTheory.TorsionAbscissa.norm_abscissa_le (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (L : PeriodPair)
    (h2 : L.g₂ ∈ Qbar) (h3 : L.g₃ ∈ Qbar) (C : WeierstrassCurve.VariableChange ℂ_[p])
    (W : WeierstrassCurve ℂ_[p])
    (hW : W = C • (⟨0, 0, 0, lamC lam (-L.g₂ / 4), lamC lam (-L.g₃ / 4)⟩ : WeierstrassCurve ℂ_[p]))
    (a1 : ‖W.a₁‖ ≤ 1) (a2 : ‖W.a₂‖ ≤ 1) (a3 : ‖W.a₃‖ ≤ 1) (a4 : ‖W.a₄‖ ≤ 1) (a6 : ‖W.a₆‖ ≤ 1)
    {n : ℕ} (hn : 0 < n) (hnp : Nat.Coprime n p) {t : ℂ} (ht : t ∉ L.lattice)
    (hnt : (n : ℂ) * t ∈ L.lattice) :
    ‖((C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) ^ 2 * (lamC lam (L.weierstrassP t) - C.r)‖ ≤ 1 := by sorry
