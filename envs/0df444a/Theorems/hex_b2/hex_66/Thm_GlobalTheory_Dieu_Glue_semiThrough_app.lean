-- Prove2me | Theorems.hex_b2.hex_66.Thm_GlobalTheory_Dieu_Glue_semiThrough_app
-- name    : GlobalTheory.Dieu.Glue.semiThrough_app
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T02:30:38.888246+00:00
-- url     : https://prove2.me/theorems/b2660df0-0280-53d5-b05d-4834c560a7d0
-- title:
--   Glue: semi Through app
-- statement:
--   The Glue construction uses the semi Through app property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDieudonneFunctorGluedConnectedEtale.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDieudonneFunctorGluedConnectedEtale.lean#L23-L25

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_11.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KatzEtDualOfIso
import Definitions.hex_bc.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConnIsEtSplitting
import Definitions.hex_62.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomEqZeroOfIsConnOfIsEt
import Definitions.hex_0e.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedExtensionPullbackAddAndPrimeSmulId
import Definitions.hex_fa.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearHomConnectedFactorThroughPartStatement
import Definitions.hex_14.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearHomEtaleFactorThroughPartStatement
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDieudonneFunctorGluedConnectedEtale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Dieu GlobalTheory.Dieu.Glue
variable {p : ℕ}

theorem GlobalTheory.Dieu.Glue.semiThrough_app {k k' : Type} [CommRing k] [CommRing k'] {σ : k →+* k'} {G' A' : PDivGroup p k'}
    {G A : PDivGroup p k} (i : A' ⟶ G') (s : SemiHom σ G' G) (q : G ⟶ A) (n : ℕ) (a : A.A n) :
    (semiThrough i s q).app n a = i.app n (s.app n (q.app n a)) := by sorry

attribute [defeq] GlobalTheory.Dieu.Glue.semiThrough_app
