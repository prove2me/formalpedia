-- Prove2me | Theorems.hex_c6.hex_f0.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__RankOne_eq_pair_2c13e196d1d4
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__RankOne_eq_pair_2c13e196d1d4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:40:17.508484+00:00
-- url     : https://prove2.me/theorems/c6f05a19-562d-5ee7-b3c5-4bfea505d2d2
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Rank One eq pair 2c13e196d1d4: P2 M Global Theory Companion Theory Hypotheses  Rank One eq pair 2c13e196d1d4
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Rank One eq pair 2c13e196d1d4 construction uses the P2 M Global Theory Companion Theory Hypotheses  Rank One eq pair 2c13e196d1d4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsIrreducibleOfClsGLEqSingle.lean#L265-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsIrreducibleOfClsGLEqSingle.lean#L265-L300

import Mathlib
import Definitions.hex_bc.hex_f8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TotallyDisjointProductIrreducible_1cc3625b64e61d10
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_5b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupercuspidalSupportUniqueGL
import Definitions.hex_ff.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCuspidalSupportIrreducibleSmoothGL
import Definitions.hex_ac.hex_61.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_4e.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMonomialOfCountZero
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_69.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsIrreducibleOfClsGLEqSingle
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.RankOne
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Published GlobalTheory.JHMult GlobalTheory.LocGL.SupportRing GlobalTheory.LocGL.UnramSupport
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V : Type} [AddCommGroup V] [Module ℂ V]
open MvPolynomial GlobalTheory.SmGL.Segment
variable {x y : IrrGL k}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__RankOne_eq_pair_2c13e196d1d4 (hx : x.IsCusp) (hy : y.IsCusp) (hl : ∀ j : ℤ, |j| ≤ 1 → x ≠ y.nu (j : ℂ))
    {m : Segment k →₀ ℕ} (hm : msum m = {x} + {y}) :
    m = Finsupp.single (single x hx) 1 + Finsupp.single (single y hy) 1 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«RankOne».«eq_pair» := P2M_GlobalTheory_CompanionTheory_Hypotheses__RankOne_eq_pair_2c13e196d1d4
