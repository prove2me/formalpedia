-- Prove2me | Theorems.hex_54.hex_15.Thm_LateralTheory_E_SpecAICPf_roots_eq
-- name    : LateralTheory.E.SpecAICPf.roots_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:30:07.340115+00:00
-- url     : https://prove2.me/theorems/54153561-0015-5ab1-8168-ca87c0724fed
-- title:
--   Spec AICPf: roots eq
-- statement:
--   The Spec AICPf construction uses the roots eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpecAICPf.lean#L68-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpecAICPf.lean#L68-L79

import Definitions.hex_57.hex_9e.Def_Development_EtaleCohomology_EtaleSheaves_FibreEqvPf
import Definitions.hex_32.hex_ee.Def_Development_EtaleCohomology_EtaleSheaves_SpecAICPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.SpecAICPf

theorem LateralTheory.E.SpecAICPf.roots_eq {R : Type} [CommRing R] [IsDomain R] {K : Type} [Field K] [Algebra R K] (hK : Function.Injective (algebraMap R K)) (L : Subalgebra R K) (hL : AIC L)
    (p : R[X]) (hp : p.Monic) : (p.map (algebraMap R L)).roots.map L.val.toRingHom = (p.map (algebraMap R K)).roots ∧
      Multiset.card (p.map (algebraMap R L)).roots = p.natDegree := by sorry
