-- Prove2me | Theorems.hex_54.hex_6b.Thm_GlobalTheory_CompanionTheory_TdDualD_core
-- name    : GlobalTheory.CompanionTheory.TdDualD.core
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:25:12.129292+00:00
-- url     : https://prove2.me/theorems/546bad22-af03-5411-a365-3056780c84a0
-- title:
--   Td Dual D: core
-- statement:
--   The Td Dual D construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/DualDOfDualQ.lean#L294-L380
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/DualDOfDualQ.lean#L294-L380

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_7a.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasisStatement
import Definitions.hex_fc.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_LatticeOpenCompactNhdsBasisStatement
import Definitions.hex_e7.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsAdicCompleteSpanAlgebraMapOfFreeFinite
import Definitions.hex_41.hex_13.Def_ReciprocityTheory_ClassFieldTheory_PadicCompatibleSequences_ExistsPadicIntOfCompatibleSeq
import Definitions.hex_13.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_DualDOfDualQ
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TdDualD
variable {G : Type} [Group G] [TopologicalSpace G]
    {LL O : Type} [Field LL] [CommRing O] [Algebra O LL]
    {V V' : Type} [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V]
    [AddCommGroup V'] [Module LL V'] [Module O V'] [IsScalarTower O LL V']
    {ρ : Representation LL G V} {ρ' : Representation LL G V'}

theorem GlobalTheory.CompanionTheory.TdDualD.core [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul LL V] [CompactSpace G]
    {Cob : (G × G → LL) → Prop}
    (hCob : ∀ z z' : G × G → LL, (∀ x, ∃ a : O, z x - z' x = algebraMap O LL a) → (Cob z ↔ Cob z'))
    {L : Formalism.WeaklyAdmissibleFiltrations.Lattice (O := O) ρ} {L' : Formalism.WeaklyAdmissibleFiltrations.Lattice (O := O) ρ'}
    {P : V →ₗ[LL] V' →ₗ[LL] LL}
    (hP : ∀ x ∈ L.T, ∀ y ∈ L'.T, ∃ a : O, P x y = algebraMap O LL a) {ϖ : O}
    (hϖ : algebraMap O LL ϖ ≠ 0) (hadic : IsAdicComplete (Ideal.span {ϖ}) ↥L.T)
    (hbasis : (nhds (0 : V)).HasBasis (fun _ : ℕ => True) (fun n => (fun x => ϖ ^ n • x) '' (L.T : Set V)))
    (htor : ∀ v : V', ∃ n : ℕ, ϖ ^ n • v ∈ L'.T)
    (hfin : ∀ r, Finite ↥(quotientCocycles L _ (Ip_stable L ϖ r)))
    (hdual : ∀ r, ∀ S', BQ L' _ (Ip_stable L' ϖ r) ≤ S' → S' ≤ quotientCocycles L' _ (Ip_stable L' ϖ r) →
      ∀ c' ∈ quotientCocycles L' _ (Ip_stable L' ϖ r),
      (∀ c ∈ quotientCocycles L _ (Ip_stable L ϖ r), (∀ s ∈ S', Cob (cupQ L L' P ϖ r c s)) →
        Cob (cupQ L L' P ϖ r c c')) → c' ∈ S')
    {S : Submodule O (G → V' ⧸ L'.T)} (hBS : BD L' ≤ S) (hSZ : S ≤ divisibleCocycles L')
    {c : G → V' ⧸ L'.T} (hc : c ∈ divisibleCocycles L')
    (H : ∀ d ∈ latticeCocycles L, (∀ s ∈ S, Cob (cupLD L' P d s)) → Cob (cupLD L' P d c)) : c ∈ S := by sorry
