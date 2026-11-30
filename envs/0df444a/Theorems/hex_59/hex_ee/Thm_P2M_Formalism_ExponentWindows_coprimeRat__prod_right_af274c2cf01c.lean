-- Prove2me | Theorems.hex_59.hex_ee.Thm_P2M_Formalism_ExponentWindows_coprimeRat__prod_right_af274c2cf01c
-- name    : P2M_Formalism_ExponentWindows_coprimeRat__prod_right_af274c2cf01c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T19:51:05.996916+00:00
-- url     : https://prove2.me/theorems/59eefdd1-1838-44df-b58c-5c4bf9bf6a81
-- title:
--   P2 M Formalism Exponent Windows coprime Rat  prod right af274c2cf01c: P2 M Formalism Exponent Windows coprime Rat  prod right af274c2cf01c
-- statement:
--   The P2 M Formalism Exponent Windows coprime Rat  prod right af274c2cf01c construction uses the P2 M Formalism Exponent Windows coprime Rat  prod right af274c2cf01c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean#L61-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean#L61-L70

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O]

theorem P2M_Formalism_ExponentWindows_coprimeRat__prod_right_af274c2cf01c (ϖ : O) (P : PowerSeries O) (S : Finset ℕ) (Q : ℕ → PowerSeries O)
    (h : ∀ s ∈ S, CoprimeRat ϖ P (Q s)) : CoprimeRat ϖ P (∏ s ∈ S, Q s) := by sorry

alias «Formalism».«ExponentWindows».«coprimeRat₂_prod_right» := P2M_Formalism_ExponentWindows_coprimeRat__prod_right_af274c2cf01c
