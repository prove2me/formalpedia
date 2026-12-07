-- Prove2me | Theorems.hex_81.hex_26.Thm_GlobalTheory_SemiMean_eq_of_rightInvariant
-- name    : GlobalTheory.SemiMean.eq_of_rightInvariant
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T21:26:20.39715+00:00
-- url     : https://prove2.me/theorems/81268897-f362-5ca4-83ae-8909921b5ddc
-- title:
--   Semi Mean: eq of right Invariant
-- statement:
--   The Semi Mean construction uses the eq of right Invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsMulRightInvariantSemi.lean#L75-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsMulRightInvariantSemi.lean#L75-L93

import Mathlib
import Definitions.hex_87.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SemidirectHaarMeasureFundamentalDomain
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Definitions.hex_0d.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocompactLatticeUnitCovolume
import Definitions.hex_0f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantSemi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.Unf.SemiFd
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.SemiMean
variable {G K : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K]
  [SecondCountableTopology K] [T2Space K] [MeasurableSpace K] [BorelSpace K]

theorem GlobalTheory.SemiMean.eq_of_rightInvariant {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [LocallyCompactSpace G] [SecondCountableTopology G] (Γ : Subgroup G) [Countable Γ] (ν m : Measure G) (𝓝 𝓕 : Set G)
    (h1 : ν.IsHaarMeasure) (h2 : IsFundamentalDomain Γ 𝓝 ν) (h3 : ν 𝓝 = 1) (k0 : SigmaFinite m) (k1 : m.IsMulRightInvariant)
    (k2 : IsFundamentalDomain Γ 𝓕 m) (k3 : m 𝓕 = 1) : m = ν := by sorry
