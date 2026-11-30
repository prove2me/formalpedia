-- Prove2me | Theorems.hex_4d.hex_77.Thm_GlobalTheory_LocalH1Finiteness_finite_cocycles_of_compact_cover
-- name    : GlobalTheory.LocalH1Finiteness.finite_cocycles_of_compact_cover
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:58:07.60492+00:00
-- url     : https://prove2.me/theorems/4d7777aa-ddf9-41de-8418-576f6f3362da
-- title:
--   Local H1 Finiteness: finite cocycles of compact cover
-- statement:
--   The Local H1 Finiteness construction uses the finite cocycles of compact cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteContinuousCocyclesLocalGaloisRep.lean#L82-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteContinuousCocyclesLocalGaloisRep.lean#L82-L265

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_87.hex_2a.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerRankVanishing
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_e1.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixingSubgroupEquivBicontinuous
import Definitions.hex_ea.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteContinuousCocyclesLocalGaloisRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction GlobalTheory.IndefiniteRowSideFullHecke.LengthValuationTwists
open GlobalTheory GlobalTheory.LocalH1Finiteness

theorem GlobalTheory.LocalH1Finiteness.finite_cocycles_of_compact_cover {l : ℕ} [Fact l.Prime] {G H V : Type} [Group G]
    [TopologicalSpace G] [Group H] [TopologicalSpace H] [CompactSpace H] [NormedAddCommGroup V]
    [IsUltrametricDist V] [NormedSpace ℚ_[l] V] [FiniteDimensional ℚ_[l] V] {L : Type} [Field L]
    [Algebra ℚ_[l] L] [Module L V] [IsScalarTower ℚ_[l] L V] [ContinuousConstSMul L V]
    (ρ : Representation L G V) (hρ : _root_.ReciprocityTheory.Gal.ContAction ρ) (hn : ∀ g v, ‖ρ g v‖ ≤ ‖v‖)
    (φ : H →* G) (hφ : Continuous φ) (hφs : Function.Surjective φ)
    (hfin : ∀ (r : ℕ) (M : Type) [AddCommGroup M] [Module (ZMod (l ^ r)) M]
      [Finite M] [TopologicalSpace M] [DiscreteTopology M]
      (rho : Representation (ZMod (l ^ r)) H M), 0 < r → _root_.ReciprocityTheory.Gal.ContAction rho →
        Finite (_root_.ReciprocityTheory.Gal.H1 rho)) :
    Module.Finite L (_root_.Formalism.WeaklyAdmissibleFiltrations.continuousCocycles ρ) := by sorry
