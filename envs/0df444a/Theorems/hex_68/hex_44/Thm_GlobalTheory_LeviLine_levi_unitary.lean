-- Prove2me | Theorems.hex_68.hex_44.Thm_GlobalTheory_LeviLine_levi_unitary
-- name    : GlobalTheory.LeviLine.levi_unitary
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T22:43:51.484263+00:00
-- url     : https://prove2.me/theorems/6844d374-d997-5e92-84d2-0d2f2be4c2a3
-- title:
--   Levi Line: levi unitary
-- statement:
--   The Levi Line construction uses the levi unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleAdaptedPlaneLocalFactor.lean#L69-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleAdaptedPlaneLocalFactor.lean#L69-L88

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_66.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TensorIdeleNormalizedAbsIdeleHalfAtInfinity
import Definitions.hex_f1.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleAdaptedPlaneLocalFactor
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
noncomputable section
open GlobalTheory GlobalTheory.LeviLine
open Matrix
variable {R : Type} [CommRing R] {n : ℕ}
variable (c : R →+* R) (J : Matrix (Fin n) (Fin n) R)
variable {c J}

theorem GlobalTheory.LeviLine.levi_unitary (hc : ∀ r, c (c r) = r) (hJ : ∀ i j, c (J j i) = -J i j) {x y : Fin n → R}
    (hxx : sf c J x x = 0) (hyy : sf c J y y = 0) (hxy : sf c J x y = 1) {t s : R} (hts : t * c s = 1) (hst : s * c t = 1) :
    (levi c J x y t s)ᵀ * J * (levi c J x y t s).map c = J := by sorry
