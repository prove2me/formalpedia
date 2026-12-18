-- Prove2me | Theorems.hex_8b.hex_9a.Thm_P2M_GlobalTheory_Dieu_Integrality_eq_zero_of_pow_smul__d89f57e49866
-- name    : P2M_GlobalTheory_Dieu_Integrality_eq_zero_of_pow_smul__d89f57e49866
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T04:36:09.032489+00:00
-- url     : https://prove2.me/theorems/8b9ac7f3-35d9-53aa-96b7-2713cbd4af38
-- title:
--   P2 M Global Theory Dieu Integrality eq zero of pow smul  d89f57e49866: P2 M Global Theory Dieu Integrality eq zero of pow smul  d89f57e49866
-- statement:
--   The P2 M Global Theory Dieu Integrality eq zero of pow smul  d89f57e49866 construction uses the P2 M Global Theory Dieu Integrality eq zero of pow smul  d89f57e49866 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DieudonneIntegralityAndFaithful.lean#L35-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DieudonneIntegralityAndFaithful.lean#L35-L36

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_89.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqRangeOfRangeEqKer
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_91.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorThroughIsogenyOfDieudonneRangeLeStatement
import Definitions.hex_ef.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedExtensionPullbackDualHomEqZeroOfIsEtStatement
import Definitions.hex_ae.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneFunctorBaseFunctorPropertiesStatement
import Definitions.hex_4e.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleGroupIsogenyBasicPropertiesStatement
import Definitions.hex_bc.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConnIsEtSplitting
import Definitions.hex_62.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomEqZeroOfIsConnOfIsEt
import Definitions.hex_b4.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualIsConnOfIsEtPDivGroup
import Definitions.hex_45.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneIntegralityAndFaithful
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu
set_option autoImplicit false
open GlobalTheory GlobalTheory.Dieu GlobalTheory.Dieu.Integrality
variable {p : ℕ} [Fact p.Prime] (T : Theory p) {k : Type} [Field k] [CharP k p] [PerfectRing k p]

theorem P2M_GlobalTheory_Dieu_Integrality_eq_zero_of_pow_smul__d89f57e49866 {G : PDivGroup p k} (n : ℕ) (m : T.M G) (h : p ^ n • m = 0) : m = 0 := by sorry

alias «GlobalTheory».«Dieu».«Integrality».«eq_zero_of_pow_smul'» := P2M_GlobalTheory_Dieu_Integrality_eq_zero_of_pow_smul__d89f57e49866
