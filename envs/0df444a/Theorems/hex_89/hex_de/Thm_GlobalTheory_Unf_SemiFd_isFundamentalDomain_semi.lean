-- Prove2me | Theorems.hex_89.hex_de.Thm_GlobalTheory_Unf_SemiFd_isFundamentalDomain_semi
-- name    : GlobalTheory.Unf.SemiFd.isFundamentalDomain_semi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T21:05:05.446893+00:00
-- url     : https://prove2.me/theorems/89de790a-d02a-5d54-b9d5-09dd15f11b41
-- title:
--   Semi Fd: is Fundamental Domain semi
-- statement:
--   The Semi Fd construction uses the is Fundamental Domain semi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SemidirectHaarMeasureFundamentalDomain.lean#L134-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SemidirectHaarMeasureFundamentalDomain.lean#L134-L234

import Mathlib
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_ad.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_TopoPolish
import Definitions.hex_87.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SemidirectHaarMeasureFundamentalDomain
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
noncomputable section
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.SemiFd
open scoped Pointwise
variable {G K : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K]
  [SecondCountableTopology K] [T2Space K] [MeasurableSpace K] [BorelSpace K]

theorem GlobalTheory.Unf.SemiFd.isFundamentalDomain_semi (N : Subgroup G) (s : K →* G) (hN : IsClosed (N : Set G)) (hs : Continuous s)
    (hc : ∀ n ∈ N, ∀ h, s h * n * (s h)⁻¹ ∈ N)
    (hinj : ∀ n ∈ N, ∀ n' ∈ N, ∀ h h', n * s h = n' * s h' → n = n' ∧ h = h')
    (ΓG : Subgroup G) (ΓK : Subgroup K) [Countable ΓK]
    (hrat : ∀ n ∈ N, ∀ h, n * s h ∈ ΓG ↔ n ∈ ΓG ∧ h ∈ ΓK)
    (μ : Measure K) [μ.IsHaarMeasure] (ν : Measure N) [ν.IsHaarMeasure] (𝓕 : Set K) (𝓝 : Set N)
    (h𝓕 : IsFundamentalDomain ΓK 𝓕 μ) (h𝓝 : IsFundamentalDomain (ΓG.subgroupOf N) 𝓝 ν) :
    IsFundamentalDomain ((ΓG ⊓ (N ⊔ s.range)).subgroupOf (N ⊔ s.range)) (semiMap N s '' (𝓕 ×ˢ 𝓝))
      (semiMeas N s μ ν) := by sorry
