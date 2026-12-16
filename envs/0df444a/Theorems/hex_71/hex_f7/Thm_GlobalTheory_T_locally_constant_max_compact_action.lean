-- Prove2me | Theorems.hex_71.hex_f7.Thm_GlobalTheory_T_locally_constant_max_compact_action
-- name    : GlobalTheory.T.locally_constant_max_compact_action
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:50:52.646187+00:00
-- url     : https://prove2.me/theorems/71f72169-f671-544b-96a7-ca029d10a675
-- title:
--   T: locally constant max compact action
-- statement:
--   The T construction uses the locally constant max compact action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyConstantMaxCompactActionStatement.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyConstantMaxCompactActionStatement.lean#L9-L14

import Mathlib
import Definitions.hex_ef.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyConstantMaxCompactAction
import Mathlib
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_ab.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyConstantMaxCompactActionStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.locally_constant_max_compact_action : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} (B : Base F E) {a a' : ℕ}
    (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' →
    ∀ (K : Subgroup (UA σ G.V'.J)), IsStab B K → ∀ φ ∈ SB (Fin a' × Fin (a + a') → Fv F B.v₁),
      IsLocallyConstant (fun k : KAt K (evFin F B.v₁) => locOp B.v₁ (om' (k.1, 1)) φ) ∧
        (Set.range fun k : KAt K (evFin F B.v₁) => locOp B.v₁ (om' (k.1, 1)) φ).Finite := by sorry
