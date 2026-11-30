-- Prove2me | Theorems.hex_c4.hex_0d.Thm_LateralTheory_KummerTheory_ConeAlgPf_sres_sum
-- name    : LateralTheory.KummerTheory.ConeAlgPf.sres_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:27:07.997579+00:00
-- url     : https://prove2.me/theorems/c40d0ae5-5ebd-5462-a755-099dc7a38437
-- title:
--   Cone Alg Pf: sres sum
-- statement:
--   The Cone Alg Pf construction uses the sres sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ConeAlgPf.lean#L59-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ConeAlgPf.lean#L59-L60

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

theorem LateralTheory.KummerTheory.ConeAlgPf.sres_sum {F : Shv Λ} {V U : Scheme.{0}} (g : V ⟶ U) {ι : Type*} (t : Finset ι) (f : ι → Sec F U) :
    Sec.res g (∑ i ∈ t, f i) = ∑ i ∈ t, Sec.res g (f i) := by sorry
