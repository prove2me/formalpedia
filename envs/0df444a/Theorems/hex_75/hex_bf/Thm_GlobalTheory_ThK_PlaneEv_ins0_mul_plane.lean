-- Prove2me | Theorems.hex_75.hex_bf.Thm_GlobalTheory_ThK_PlaneEv_ins0_mul_plane
-- name    : GlobalTheory.ThK.PlaneEv.ins0_mul_plane
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:30:29.819932+00:00
-- url     : https://prove2.me/theorems/75bfe483-558b-5ca9-9088-9fa52bba274d
-- title:
--   Plane Ev: ins0 mul plane
-- statement:
--   The Plane Ev construction uses the ins0 mul plane property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfPlaneDerivativeVanishing.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfPlaneDerivativeVanishing.lean#L13-L19

import Mathlib
import Definitions.hex_b9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesInsertZero
import Definitions.hex_ca.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfPlaneDerivativeVanishing
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneEv
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneEv
open scoped Classical

theorem GlobalTheory.ThK.PlaneEv.ins0_mul_plane {F : Type} [Field F] [NumberField F] {n d d₁ : ℕ} (hd : d = d₁ + 2)
    (x₁ : Fin n × Fin d₁ → mixedEmbedding.mixedSpace F) (β : Fin n × Fin d → mixedEmbedding.mixedSpace F)
    (hβ : IsPl hd β) (i : Fin n × Fin d) : ins0 hd x₁ i * β i = 0 := by sorry
