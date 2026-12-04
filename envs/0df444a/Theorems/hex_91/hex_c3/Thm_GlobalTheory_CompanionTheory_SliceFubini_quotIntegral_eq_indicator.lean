-- Prove2me | Theorems.hex_91.hex_c3.Thm_GlobalTheory_CompanionTheory_SliceFubini_quotIntegral_eq_indicator
-- name    : GlobalTheory.CompanionTheory.SliceFubini.quotIntegral_eq_indicator
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T17:55:20.950238+00:00
-- url     : https://prove2.me/theorems/91c3e5a4-2137-5c7f-a256-2954c0c4d203
-- title:
--   Slice Fubini: quot Integral eq indicator
-- statement:
--   The Slice Fubini construction uses the quot Integral eq indicator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsQuotNormaliserIndicator.lean#L32-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsQuotNormaliserIndicator.lean#L32-L39

import Mathlib
import Definitions.hex_8f.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotIntegralZero
import Definitions.hex_a1.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralNonnegNormaliserEq
import Definitions.hex_39.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteTwConjOfIsTest
import Definitions.hex_e1.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralTsumEnormNeTop
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_50.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockMahlerBound
import Definitions.hex_d7.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsQuotNormaliserIndicator
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Set
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open scoped ENNReal Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SliceFubini
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

theorem GlobalTheory.CompanionTheory.SliceFubini.quotIntegral_eq_indicator {μ : Measure G} [μ.IsMulLeftInvariant] [SFinite μ] (H : Subgroup G)
    [Countable H] {D : Set G} (hDm : MeasurableSet D) (hD : ∀ g : G, ∃! h : H, (h : G) * g ∈ D)
    {f : G → ℂ} (hf : Measurable f) (hfH : ∀ h ∈ H, ∀ g, f (h * g) = f g) :
    quotIntegral μ H Measure.count f = ∫ x, D.indicator f x ∂μ := by sorry
