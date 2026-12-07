-- Prove2me | Theorems.hex_75.hex_0a.Thm_GlobalTheory_T_local_flip_match_surjective
-- name    : GlobalTheory.T.local_flip_match_surjective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:09:30.373912+00:00
-- url     : https://prove2.me/theorems/750a842b-3e0b-5125-9413-21ac29e4ee42
-- title:
--   T: local flip match surjective
-- statement:
--   The T construction uses the local flip match surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalFlipMatchSurjectiveStatement.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalFlipMatchSurjectiveStatement.lean#L16-L21

import Mathlib
import Definitions.hex_65.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFlipMatchSurjective
import Mathlib
import Definitions.hex_c1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocPart
import Definitions.hex_cb.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocIsoRefl
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InsP
import Definitions.hex_48.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFlipMatchSurjectiveStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes ValuativeRel
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.StdPairCone GlobalTheory.EvZeroStd
open GlobalTheory.Doubling (absE)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.local_flip_match_surjective : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E},
    IsCMExt F E σ → ∀ {n d : ℕ} (X : Spc F E n) (Y : Spc F E d), X.J.det ≠ 0 → Y.J.det ≠ 0 →
    ∀ {v : Pl F} (t : E →ₐ[F] Fv F v) (b : GL (Fin n) (Fv F v)) (c : GL (Fin d) (Fv F v)) (P Q : Matrix (Fin n) (Fin d) (Fv F v)),
      ∃ u : Matrix (Fin n) (Fin d) (AE F E), At (evFin F v) u ∧ GlobalTheory.FlipMatch.coX t b c u = P ∧
        GlobalTheory.FlipMatch.coY σ X Y t b c u = Q := by sorry
