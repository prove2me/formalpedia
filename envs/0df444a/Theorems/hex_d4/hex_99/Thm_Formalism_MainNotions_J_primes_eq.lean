-- Prove2me | Theorems.hex_d4.hex_99.Thm_Formalism_MainNotions_J_primes_eq
-- name    : Formalism.MainNotions.J.primes_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:10:27.52762+00:00
-- url     : https://prove2.me/theorems/d49994df-d6d4-5c4e-a98b-9766a7074614
-- title:
--   J: primes eq
-- statement:
--   The J construction uses the primes eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/GandSa.lean#L80-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/GandSa.lean#L80-L90

import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_be.hex_4b.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSa
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.MainNotions.G
open scoped BigOperators
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.J.primes_eq (L : SizeData₂ D) :
    (AuxBlock8.primesResidueBelow D L.sc.X').filter
      (fun p => L.sc.x ^ (L.sc.eps / 4) ≤ (addOrderOf (hP D p) : ℝ)) = largeOrderResiduePrimes L := by sorry
