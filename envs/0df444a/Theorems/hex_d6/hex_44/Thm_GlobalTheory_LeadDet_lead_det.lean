-- Prove2me | Theorems.hex_d6.hex_44.Thm_GlobalTheory_LeadDet_lead_det
-- name    : GlobalTheory.LeadDet.lead_det
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:54:55.370831+00:00
-- url     : https://prove2.me/theorems/d644bc27-6ccd-4569-88f0-c8d4b2ae0f02
-- title:
--   Lead Det: lead det
-- statement:
--   The Lead Det construction uses the lead det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeadDet.lean#L8-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeadDet.lean#L8-L58

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColsComplete
import Definitions.hex_e0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeadDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.LeadDet

theorem GlobalTheory.LeadDet.lead_det : ∀ (R C : Type) [CommRing R] [Field C] (f : R →+* C) (ξ ν : R) (N : ℕ) (F G : Matrix (Fin N) (Fin N) R) (lam : C), F * G = (ξ * ν) • (1 : Matrix (Fin N) (Fin N) R) → IotaScalar (F.map f) (G.map f) (G.map f).rank lam → Lead f ξ F.det (G.map f).rank (lam * f ν ^ (G.map f).rank) := by sorry
