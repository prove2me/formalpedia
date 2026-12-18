-- Prove2me | Theorems.hex_5c.hex_01.Thm_GlobalTheory_Ord2_VanishNarrow_valuation_lt_one
-- name    : GlobalTheory.Ord2.VanishNarrow.valuation_lt_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T11:51:12.594061+00:00
-- url     : https://prove2.me/theorems/5c01d2b7-fdf5-56d2-965a-d9920c839aa1
-- title:
--   Vanish Narrow: valuation lt one
-- statement:
--   The Vanish Narrow construction uses the valuation lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/VanishOrdOfKatoUseN.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/VanishOrdOfKatoUseN.lean#L19-L22

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_f9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VanishOrdOfKatoUse
import Definitions.hex_fe.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KatoEulerSystems_KatoNOfKato
import Definitions.hex_14.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VanishOrdOfKatoUseN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.VanishNarrow
open Polynomial
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]
omit [Fact l.Prime]

theorem GlobalTheory.Ord2.VanishNarrow.valuation_lt_one {A : ValuationSubring Ω} (h : OverL l A) : A.valuation (l : Ω) < 1 := by sorry
