-- Prove2me | Theorems.hex_9b.hex_3c.Thm_Formalism_MainNotions_SchurIrreducible_etaV_sq
-- name    : Formalism.MainNotions.SchurIrreducible.etaV_sq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:47:08.672695+00:00
-- url     : https://prove2.me/theorems/9b3cc3b7-ef60-425c-9a80-e32e451a5b20
-- title:
--   Schur Irreducible: eta V sq
-- statement:
--   The Schur Irreducible construction uses the eta V sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SchurIrreducible.lean#L396-L397
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SchurIrreducible.lean#L396-L397

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SchurIrreducible
open Matrix MeasureTheory
open Formalism.BasicNotions.TH
open NumberField IsDedekindDomain
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem Formalism.MainNotions.SchurIrreducible.etaV_sq (w : HeightOneSpectrum (𝓞 F)) : (etaV (E := E) w) ^ 2 = 1 := by sorry
