-- Prove2me | Theorems.hex_d1.hex_95.Thm_GlobalTheory_KPartLocConst_locOp_kpart
-- name    : GlobalTheory.KPartLocConst.locOp_kpart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:26:56.286327+00:00
-- url     : https://prove2.me/theorems/d19539bd-7a8b-5db7-a972-edab64094b01
-- title:
--   KPart Loc Const: loc Op kpart
-- statement:
--   The KPart Loc Const construction uses the loc Op kpart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyConstantMaxCompactAction.lean#L16-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyConstantMaxCompactAction.lean#L16-L69

import Mathlib
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExists
import Definitions.hex_2d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepSmoothAtFinitePlaceStatement
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_97.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedAdelicLatticeClosureStatement
import Definitions.hex_02.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativelyCompactStabilizerStatement
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_1b.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftLeftInvariant
import Definitions.hex_ef.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyConstantMaxCompactAction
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
open scoped TensorProduct Topology
noncomputable section
open GlobalTheory GlobalTheory.KPartLocConst

theorem GlobalTheory.KPartLocConst.locOp_kpart : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} (B : Base F E) {a a' : ℕ}
    (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' →
    ∀ (K : Subgroup (UA σ G.V'.J)), IsStab B K → ∀ φ ∈ SB (Fin a' × Fin (a + a') → Fv F B.v₁),
      IsLocallyConstant (fun k : KAt K (evFin F B.v₁) => locOp B.v₁ (om' (k.1, 1)) φ) ∧
        (Set.range fun k : KAt K (evFin F B.v₁) => locOp B.v₁ (om' (k.1, 1)) φ).Finite := by sorry
