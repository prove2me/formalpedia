-- Prove2me | Theorems.hex_cc.hex_c5.Thm_LateralTheory_Q_SDetectCut_surj_of_prime
-- name    : LateralTheory.Q.SDetectCut.surj_of_prime
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:43:42.728131+00:00
-- url     : https://prove2.me/theorems/ccc596a7-77ef-5e3d-850a-593acf7dfac9
-- title:
--   SDetect Cut: surj of prime
-- statement:
--   The SDetect Cut construction uses the surj of prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SDetectCut.lean#L25-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SDetectCut.lean#L25-L32

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Definitions.hex_a9.hex_17.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SDetectCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual UpperTheory.V.ZK
open LateralTheory LateralTheory.Q LateralTheory.Q.SDetectCut

theorem LateralTheory.Q.SDetectCut.surj_of_prime {A k : Type} [CommRing A] [CommRing k] (f : A →+* k) (hp : (Nat.card k).Prime) :
    Function.Surjective f := by sorry
