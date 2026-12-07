-- Prove2me | Theorems.hex_c3.hex_65.Thm_UpperTheory_exists_lattice_index_of_injective_endomorphism
-- name    : UpperTheory.exists_lattice_index_of_injective_endomorphism
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:12:58.856525+00:00
-- url     : https://prove2.me/theorems/c365ed67-d38f-5a05-9b7f-f65248f2cfcb
-- title:
--   Upper Theory: exists lattice index of injective endomorphism
-- statement:
--   The Upper Theory construction uses the exists lattice index of injective endomorphism property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IdeleLatticeFacts/ExistsLatticeIndexOfInjectiveEndomorphism.lean#L232-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IdeleLatticeFacts/ExistsLatticeIndexOfInjectiveEndomorphism.lean#L232-L242

import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_29.hex_d4.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutEtaB
import Definitions.hex_82.hex_09.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatRepBI
import Definitions.hex_92.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PLocalLatticeIndex
import Definitions.hex_18.hex_82.Def_Development_AutomorphicArithmetic_IdeleLatticeFacts_ExistsLatticeIndexOfInjectiveEndomorphism
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix Topology Kronecker ComplexOrder Classical
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil GlobalTheory.FinLatF GlobalTheory.RealWeilF GlobalTheory.WeilPartsF
open PositivityTheory.ThKW PositivityTheory.ThKW.AutEtaA
open UpperTheory.TP.W

theorem UpperTheory.exists_lattice_index_of_injective_endomorphism :
    ∀ {E V : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E)) [AddCommGroup V]
        [Module (P.adicCompletion E) V] [Module (P.adicCompletionIntegers E) V]
        [IsScalarTower (P.adicCompletionIntegers E) (P.adicCompletion E) V]
        (L : Submodule (P.adicCompletionIntegers E) V) (T : V →ₗ[P.adicCompletion E] V),
        L.FG → Submodule.span (P.adicCompletion E) (L : Set V) = ⊤ → Function.Injective T →
        ∃ i j : ℕ, idx L (L.map (T.restrictScalars (P.adicCompletionIntegers E))) = Ideal.absNorm P.asIdeal ^ i ∧
          idx (L.map (T.restrictScalars (P.adicCompletionIntegers E))) L = Ideal.absNorm P.asIdeal ^ j ∧
          Valued.v (LinearMap.det T) = WithZero.exp ((i : ℤ) - j) := by sorry
