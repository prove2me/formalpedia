-- Prove2me | Theorems.hex_ba.hex_8e.Thm_UpperTheory_V_GradeZeroInterpolatingElement_ptIn
-- name    : UpperTheory.V.GradeZeroInterpolatingElement.ptIn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:33:02.994488+00:00
-- url     : https://prove2.me/theorems/ba8e7b85-c27b-5fb2-beae-ed52c822a043
-- title:
--   Grade Zero Interpolating Element: pt In
-- statement:
--   The Grade Zero Interpolating Element construction uses the pt In property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/PtInSmul.lean#L66-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/PtInSmul.lean#L66-L93

import Definitions.hex_6e.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LocDefs
import Definitions.hex_22.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_OnCompMap
import Definitions.hex_66.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EiiUnit
import Definitions.hex_f7.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_PtInSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement

theorem UpperTheory.V.GradeZeroInterpolatingElement.ptIn :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c), D.Good → ∀ (K : Type) [CommRing K] [Algebra c.O K] (r : G ℚ Ω →* M4 K), D.PtIn K r → D.Mult r ∧ D.UnrT r 1 ∧ D.Nrm r ∧ D.eqL (r.comp (D.Gp l).subtype) ∧ (∀ p ∈ D.Sb, D.eqP p (r.comp (D.Gp p).subtype)) ∧ (∀ i, Matrix.single i i (1 : K) ∈ Submodule.span K (Set.range r)) ∧ ∀ (K' : Type) [CommRing K'] [Algebra c.O K'] (f : K →ₐ[c.O] K'), D.PtIn K' (mapRep (f : K →+* K') r) := by sorry
