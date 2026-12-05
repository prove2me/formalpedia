-- Prove2me | Theorems.hex_d9.hex_82.Thm_GlobalTheory_Mem_GroupLoc_Dual_comb
-- name    : GlobalTheory.Mem.GroupLoc.Dual.comb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T19:27:31.527887+00:00
-- url     : https://prove2.me/theorems/d982f314-1ec2-5faa-b071-2733d9eedf28
-- title:
--   Dual: comb
-- statement:
--   The Dual construction uses the comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SymmetricPositionColumnCondIffCongruenceConj.lean#L118-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SymmetricPositionColumnCondIffCongruenceConj.lean#L118-L191

import Mathlib
import Definitions.hex_26.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymAllowed
import Definitions.hex_9c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimPartsAtIffBadAndOff
import Definitions.hex_b8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjIdempotentSubOneMemPlaceIdeal
import Definitions.hex_ab.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianFormMiddleSymmetricFrameNotOneAt
import Definitions.hex_8c.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianE0SymmetricFrame
import Definitions.hex_ed.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnipotentDualVectorPairingSymmetricFrameModPlace
import Definitions.hex_47.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagDualVectorPairingSymmetricFrameModPlace
import Definitions.hex_06.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianZ0SymmetricFrame
import Definitions.hex_4b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InModIffForallPlaceMemSpanModulo
import Definitions.hex_ea.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymmetricPositionColumnCondIffCongruenceConj
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_21.hex_13.Thm_Formalism_L2_SG_Pf_RedConj0Pf_comb
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_a0.hex_81.Thm_Formalism_NormUnitaryCountingLemmas_NMul_comb
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ConcreteSettingExists MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.GroupLoc GlobalTheory.Mem.GroupLoc.Dual
open GlobalTheory.SeeConjRead (flagV)
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {ρ k n : ℕ}

theorem GlobalTheory.Mem.GroupLoc.Dual.comb (hn : n = 2 * ρ + k + 1) (e f : Fin ρ → M) (z : M) (b ε εd : Fin k → M) (W W' : Submodule R M)
    (T T' : M → M) (hneg : T' (-z) = -T' z) (P : Fin n → Fin n → Prop)
    (hcol : ∀ i S, T (flagV ρ k n e f ε z i) ∈ Submodule.span R (flagV ρ k n e f ε z '' S) ⊔ W ↔ ∀ j ∉ S, P j i)
    (hrow : ∀ j S, T' (flagV ρ k n f e εd (-z) j) ∈ Submodule.span R (flagV ρ k n f e εd (-z) '' S) ⊔ W' ↔
      ∀ i ∉ S, P j i)
    (hcase : (ε = b ∧ ∀ i, T' (b i) ∈ W') ∨ (εd = (fun i => b (Fin.rev i)) ∧ ∀ i, T (b i) ∈ W)) :
    (∀ i, T (flagV ρ k n e f ε z i) ∈ Submodule.span R (flagV ρ k n e f ε z '' {j | symAllowed ρ k i j}) ⊔ W) ↔
      ((∀ a : Fin ρ, T (e a) ∈ Submodule.span R (e '' {c | c.1 < a.1}) ⊔ W) ∧
        T z ∈ Submodule.span R (Set.range e) ⊔ W ∧
        ∀ i : Fin k, T (b i) ∈ Submodule.span R (Set.range e ∪ b '' {j | j.1 < i.1}) ⊔ W) ∧
      ((∀ a : Fin ρ, T' (e a) ∈ Submodule.span R (e '' {c | c.1 < a.1}) ⊔ W') ∧
        T' z ∈ Submodule.span R (Set.range e) ⊔ W' ∧
        ∀ i : Fin k, T' (b i) ∈ Submodule.span R (Set.range e ∪ b '' {j | j.1 < i.1}) ⊔ W') := by sorry
