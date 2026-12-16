-- Prove2me | Theorems.hex_cb.hex_38.Thm_P2M_GlobalTheory_HighWtEmb_NabInter___rename_ne_ff7469bd2260
-- name    : P2M_GlobalTheory_HighWtEmb_NabInter___rename_ne_ff7469bd2260
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T13:40:03.969925+00:00
-- url     : https://prove2.me/theorems/cb38d323-7517-5361-a797-a680ff88d121
-- title:
--   P2 M Global Theory High Wt Emb Nab Inter   rename ne ff7469bd2260: P2 M Global Theory High Wt Emb Nab Inter   rename ne ff7469bd2260
-- statement:
--   The P2 M Global Theory High Wt Emb Nab Inter   rename ne ff7469bd2260 construction uses the P2 M Global Theory High Wt Emb Nab Inter   rename ne ff7469bd2260 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemDualWeylProductSpanOfFactorwiseDualWeyl.lean#L179-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemDualWeylProductSpanOfFactorwiseDualWeyl.lean#L179-L188

import Mathlib
import Definitions.hex_75.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockSub
import Definitions.hex_0f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDualWeylWeightProjector
import Definitions.hex_b1.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDualWeylProductSpanOfFactorwiseDualWeyl
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpTie GlobalTheory.ExpFrame Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds Formalism.CohomologicalDescent.LD Formalism.RankGapBounds.FormsTensorLocalization
open MvPolynomial Formalism.GradedWeylDivisibility GlobalTheory.HighWtEmb
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HighWtEmb GlobalTheory.HighWtEmb.NabInter
variable {k : Type} [Field k]
variable (N : ℕ) {ι : Type} [DecidableEq ι]

theorem P2M_GlobalTheory_HighWtEmb_NabInter___rename_ne_ff7469bd2260 (τ σ : ι) (h : σ ≠ τ) (f : MvPolynomial (Fin N × Fin N) k) :
    Ψ N τ (rename (fun v : Fin N × Fin N => ((σ, v) : BVar N ι)) f) =
      map (algebraMap k (MvPolynomial (Fin N × Fin N) k))
        (rename (fun v : Fin N × Fin N => (⟨(σ, v), h⟩ : OVar N τ)) f) := by sorry

alias «GlobalTheory».«HighWtEmb».«NabInter».«Ψ_rename_ne» := P2M_GlobalTheory_HighWtEmb_NabInter___rename_ne_ff7469bd2260
