-- Prove2me | Theorems.hex_66.hex_cd.Thm_GlobalTheory_PlaneSkewSig_transpose_mulVec_eq_zero
-- name    : GlobalTheory.PlaneSkewSig.transpose_mulVec_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:44:28.408222+00:00
-- url     : https://prove2.me/theorems/66cdaadd-da6a-54df-b7e2-3161e41fd3ed
-- title:
--   Plane Skew Sig: transpose mul Vec eq zero
-- statement:
--   The Plane Skew Sig construction uses the transpose mul Vec eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasHermitianSignatureHyperbolicPlaneOrthCompleme.lean#L51-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasHermitianSignatureHyperbolicPlaneOrthCompleme.lean#L51-L56

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0c.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLowLat
import Definitions.hex_6e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasHermitianSignatureComplementHyperbolicPlane
import Definitions.hex_76.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasHermitianSignatureHyperbolicPlaneOrthCompleme
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix nonZeroDivisors
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.PlaneSkew
noncomputable section
open GlobalTheory GlobalTheory.PlaneSkewSig
open Matrix

theorem GlobalTheory.PlaneSkewSig.transpose_mulVec_eq_zero {m k : ℕ} (ι : Matrix (Fin m) (Fin k) ℂ) (v : Fin m → ℂ)
    (h : ∀ u, (ι *ᵥ u) ⬝ᵥ v = 0) : ιᵀ *ᵥ v = 0 := by sorry
