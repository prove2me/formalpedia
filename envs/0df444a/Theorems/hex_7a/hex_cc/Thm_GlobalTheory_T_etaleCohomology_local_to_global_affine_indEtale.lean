-- Prove2me | Theorems.hex_7a.hex_cc.Thm_GlobalTheory_T_etaleCohomology_local_to_global_affine_indEtale
-- name    : GlobalTheory.T.etaleCohomology_local_to_global_affine_indEtale
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:37:03.973141+00:00
-- url     : https://prove2.me/theorems/7acc3920-4ee8-5ac2-b455-06d957b4138e
-- title:
--   T: etale Cohomology local to global affine ind Etale
-- statement:
--   The T construction uses the etale Cohomology local to global affine ind Etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCohomologyLocalToGlobalAffineIndEtaleStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCohomologyLocalToGlobalAffineIndEtaleStatement.lean#L6-L7

import Mathlib
import Definitions.hex_5a.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyLocalToGlobalAffineIndEtale
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_08.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyLocalToGlobalAffineIndEtaleStatement
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC

theorem GlobalTheory.T.etaleCohomology_local_to_global_affine_indEtale : ∀ (q : ℕ) (B : Type) [CommRing B] {Y : Scheme.{0}} (f : Y ⟶ Spec (CommRingCat.of B)) [QuasiCompact f] [QuasiSeparated f], IsUnit (q : B) → ∀ i : ℤ, (∀ (A : Type) [CommRing A] [Algebra B A], SH A → IndEt B A → Eqv _ (sch.map (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap B A))))) (tw q i)) → Eqv _ (sch.map f) (tw q i) := by sorry
