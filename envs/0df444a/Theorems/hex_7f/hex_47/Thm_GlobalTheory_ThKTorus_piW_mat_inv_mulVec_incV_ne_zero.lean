-- Prove2me | Theorems.hex_7f.hex_47.Thm_GlobalTheory_ThKTorus_piW_mat_inv_mulVec_incV_ne_zero
-- name    : GlobalTheory.ThKTorus.piW_mat_inv_mulVec_incV_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:14:05.939433+00:00
-- url     : https://prove2.me/theorems/7f4720d1-b0be-546c-b2a3-709b8cc790c5
-- title:
--   Th KTorus: pi W mat inv mul Vec inc V ne zero
-- statement:
--   The Th KTorus construction uses the pi W mat inv mul Vec inc V ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryInverseInfiniteNonzero.lean#L12-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryInverseInfiniteNonzero.lean#L12-L36

import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_9f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianTensorSkewHermitianSplitSymplecticPair
import Definitions.hex_41.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryInverseInfiniteNonzero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus
open GlobalTheory GlobalTheory.ThKTorus

theorem GlobalTheory.ThKTorus.piW_mat_inv_mulVec_incV_ne_zero : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (g : UA σ J) (x : Fin n → E), x ≠ 0 →
    (fun k => piW B.τ₁ ((mat g⁻¹ *ᵥ incV F x) k)) ≠ 0 := by sorry
