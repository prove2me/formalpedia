-- Prove2me | Theorems.hex_87.hex_c5.Thm_GlobalTheory_SelLeftExact_map_eq_zero
-- name    : GlobalTheory.SelLeftExact.map_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:49:22.632455+00:00
-- url     : https://prove2.me/theorems/87c5e758-051c-5364-82bd-8b5157a66ad5
-- title:
--   Sel Left Exact: map eq zero
-- statement:
--   The Sel Left Exact construction uses the map eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SelmerFunctorLeftExactTorsionCoefficients.lean#L201-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SelmerFunctorLeftExactTorsionCoefficients.lean#L201-L212

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_79.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerFunctorLeftExactTorsionCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
open GlobalTheory GlobalTheory.SelLeftExact
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
variable (bkP : BKPh X) (i : X.Tw) (s : X.Sig i) {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [Algebra (X.O0 i) Λ]
  (κ : GE N →* Λˣ) (Q : Finset (PlE D.host))

theorem GlobalTheory.SelLeftExact.map_eq_zero (h : NoInv i s κ) {B C : Type} [AddCommGroup B] [Module Λ B] [AddCommGroup C] [Module Λ C]
    (hC : Tors Λ C) (q : B →ₗ[Λ] C) (m : Fin D.R.r → B)
    (hm : ∀ g a, q ((repOn (Tgl i s) κ B g m - m) a) = 0) (a : Fin D.R.r) : q (m a) = 0 := by sorry
