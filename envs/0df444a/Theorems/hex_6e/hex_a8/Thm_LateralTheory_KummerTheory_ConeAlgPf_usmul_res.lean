-- Prove2me | Theorems.hex_6e.hex_a8.Thm_LateralTheory_KummerTheory_ConeAlgPf_usmul_res
-- name    : LateralTheory.KummerTheory.ConeAlgPf.usmul_res
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:27:00.186226+00:00
-- url     : https://prove2.me/theorems/6ea8d86c-a686-55c8-b791-203ae60a491c
-- title:
--   Cone Alg Pf: usmul res
-- statement:
--   The Cone Alg Pf construction uses the usmul res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ConeAlgPf.lean#L69-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ConeAlgPf.lean#L69-L71

import Definitions.hex_9a.hex_cf.Def_Development_EtaleCohomology_KummerTheory_FinalTheorems
import Definitions.hex_a3.hex_52.Def_Development_EtaleCohomology_KummerTheory_ConeAlgPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.ConeAlgPf
open LateralTheory.KummerTheory.LHCut
variable {Λ : Type} [CommRing Λ]
variable {I J K : Cx Λ} {r : ℕ → ℕ} {M : ℕ}

theorem LateralTheory.KummerTheory.ConeAlgPf.usmul_res {F : Shv Λ} {V U : Scheme.{0}} (g : V ⟶ U) (u : ℤˣ) (a : Sec F U) :
    Sec.res g (u • a) = u • Sec.res g a := by sorry
