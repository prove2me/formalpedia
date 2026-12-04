-- Prove2me | Theorems.hex_70.hex_af.Thm_GlobalTheory_HeightCounting_FracCharZero_charZero_of_injective
-- name    : GlobalTheory.HeightCounting.FracCharZero.charZero_of_injective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:27:06.46284+00:00
-- url     : https://prove2.me/theorems/70af609e-c7be-560d-af27-7beb6b6b535a
-- title:
--   Frac Char Zero: char Zero of injective
-- statement:
--   The Frac Char Zero construction uses the char Zero of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CharZeroFractionRingCoefficientRing.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CharZeroFractionRingCoefficientRing.lean#L27-L31

import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_08.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharZeroFractionRingCoefficientRing
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FracCharZero

theorem GlobalTheory.HeightCounting.FracCharZero.charZero_of_injective {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S] [CharZero R]
    (f : R →+* S) (hf : Function.Injective f) : CharZero S := by sorry
