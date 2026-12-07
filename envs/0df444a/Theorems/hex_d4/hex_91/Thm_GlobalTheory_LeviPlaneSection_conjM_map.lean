-- Prove2me | Theorems.hex_d4.hex_91.Thm_GlobalTheory_LeviPlaneSection_conjM_map
-- name    : GlobalTheory.LeviPlaneSection.conjM_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:42:34.947774+00:00
-- url     : https://prove2.me/theorems/d491d1ef-d1e8-5080-9594-5153e74ca4a1
-- title:
--   Levi Plane Section: conj M map
-- statement:
--   The Levi Plane Section construction uses the conj M map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPlaneComplementForm.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPlaneComplementForm.lean#L39-L41

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_b1.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneComplementForm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.LeviPlaneSection
open Matrix
variable {S : Type*} [CommRing S] {m : Type*} [Fintype m] [DecidableEq m] {k : ℕ}

theorem GlobalTheory.LeviPlaneSection.conjM_map {T : Type*} [CommRing T] (f : S →+* T) (Q : Matrix m (Fin k ⊕ Fin 2) S) (R : Matrix (Fin k ⊕ Fin 2) m S)
    (a : Matrix (Fin k) (Fin k) S) : (conjM Q R a).map f = conjM (Q.map f) (R.map f) (a.map f) := by sorry
