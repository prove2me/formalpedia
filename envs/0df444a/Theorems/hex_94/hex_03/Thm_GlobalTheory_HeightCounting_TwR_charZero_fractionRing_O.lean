-- Prove2me | Theorems.hex_94.hex_03.Thm_GlobalTheory_HeightCounting_TwR_charZero_fractionRing_O
-- name    : GlobalTheory.HeightCounting.TwR.charZero_fractionRing_O
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:26:32.146494+00:00
-- url     : https://prove2.me/theorems/94032698-f6db-52d7-8a56-c33f936af755
-- title:
--   Tw R: char Zero fraction Ring O
-- statement:
--   The Tw R construction uses the char Zero fraction Ring O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CharZeroFractionRingCoefficientRing.lean#L37-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CharZeroFractionRingCoefficientRing.lean#L37-L46

import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_08.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharZeroFractionRingCoefficientRing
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
open GlobalTheory GlobalTheory.HeightCounting

theorem GlobalTheory.HeightCounting.TwR.charZero_fractionRing_O : ∀ (D : D7) (T : TwR D.LL0 D.nd) (i : T.Tw),
    CharZero (FractionRing (T.O i)) := by sorry
