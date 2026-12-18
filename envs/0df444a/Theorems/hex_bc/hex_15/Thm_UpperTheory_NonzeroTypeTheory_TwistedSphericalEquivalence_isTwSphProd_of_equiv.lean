-- Prove2me | Theorems.hex_bc.hex_15.Thm_UpperTheory_NonzeroTypeTheory_TwistedSphericalEquivalence_isTwSphProd_of_equiv
-- name    : UpperTheory.NonzeroTypeTheory.TwistedSphericalEquivalence.isTwSphProd_of_equiv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T10:53:07.37651+00:00
-- url     : https://prove2.me/theorems/bc154ed9-4721-54f9-8009-93a62f55ced6
-- title:
--   Twisted Spherical Equivalence: is Tw Sph Prod of equiv
-- statement:
--   The Twisted Spherical Equivalence construction uses the is Tw Sph Prod of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/TwistedSphericalEquivalence.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/TwistedSphericalEquivalence.lean#L9-L15

import Definitions.hex_45.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_FiniteDimensionalTranslationCoordinates
import Definitions.hex_1b.hex_01.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_TwistedSphericalEquivalence
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.NonzeroTypeTheory
open UpperTheory.NonzeroTypeTheory.TwistedSphericalEquivalence

theorem UpperTheory.NonzeroTypeTheory.TwistedSphericalEquivalence.isTwSphProd_of_equiv {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {n : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (GL (Fin n) k) V} {ρ' : Representation ℂ (GL (Fin n) k) W} (e : ρ.Equiv ρ')
    {s : ℕ} {d : Fin s → ℕ} {hd : ∑ a, d a = n} {η : Fin s → kˣ →* ℂˣ}
    (h : UpperTheory.TNZ.IsTwSphProd ρ' d hd η) : UpperTheory.TNZ.IsTwSphProd ρ d hd η := by sorry
