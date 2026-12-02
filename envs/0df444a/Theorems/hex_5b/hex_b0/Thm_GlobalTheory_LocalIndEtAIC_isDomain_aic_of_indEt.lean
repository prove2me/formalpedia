-- Prove2me | Theorems.hex_5b.hex_b0.Thm_GlobalTheory_LocalIndEtAIC_isDomain_aic_of_indEt
-- name    : GlobalTheory.LocalIndEtAIC.isDomain_aic_of_indEt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:25:23.20215+00:00
-- url     : https://prove2.me/theorems/5bb0cb44-1506-55d9-be52-b3299abee175
-- title:
--   Local Ind Et AIC: is Domain aic of ind Et
-- statement:
--   The Local Ind Et AIC construction uses the is Domain aic of ind Et property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsDomainMonicRootsOfIsIndEtaleLocal.lean#L18-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsDomainMonicRootsOfIsIndEtaleLocal.lean#L18-L94

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_13.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FlatMapMaximalIdealIsSeparable
import Definitions.hex_4a.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDomainMonicRootsOfIsIndEtaleLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.EtC
open GlobalTheory GlobalTheory.LocalIndEtAIC
open Polynomial IsLocalRing

theorem GlobalTheory.LocalIndEtAIC.isDomain_aic_of_indEt : ∀ (T O : Type) [CommRing T] [CommRing O] [IsLocalRing O] [Algebra T O],
    IndEt T O → (∀ (E : Type) [CommRing E] [Algebra T E] [Algebra.Etale T E] (P : Ideal E) [P.IsPrime],
      IsDomain (Localization.AtPrime P) ∧ AIC (Localization.AtPrime P)) → IsDomain O ∧ AIC O := by sorry
