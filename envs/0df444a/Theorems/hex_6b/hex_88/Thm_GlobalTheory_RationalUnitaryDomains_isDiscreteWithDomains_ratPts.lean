-- Prove2me | Theorems.hex_6b.hex_88.Thm_GlobalTheory_RationalUnitaryDomains_isDiscreteWithDomains_ratPts
-- name    : GlobalTheory.RationalUnitaryDomains.isDiscreteWithDomains_ratPts
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:27:50.875238+00:00
-- url     : https://prove2.me/theorems/6b88388b-be70-5eb2-b475-5219f954e391
-- title:
--   Rational Unitary Domains: is Discrete With Domains rat Pts
-- statement:
--   The Rational Unitary Domains construction uses the is Discrete With Domains rat Pts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnitaryRationalPointsCountableDiscreteFundDomain.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnitaryRationalPointsCountableDiscreteFundDomain.lean#L26-L27

import Mathlib
import Definitions.hex_0a.hex_66.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_AdelicUnitaryHaarMeasure
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_62.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryRationalPointsCountableDiscreteFundDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryHaarMeasure MeasureTheory
open GlobalTheory GlobalTheory.RationalUnitaryDomains

theorem GlobalTheory.RationalUnitaryDomains.isDiscreteWithDomains_ratPts : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → IsDiscreteWithDomains (ratPts (AF F) σ J) := by sorry
