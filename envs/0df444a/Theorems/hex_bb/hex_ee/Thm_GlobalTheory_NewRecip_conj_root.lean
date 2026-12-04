-- Prove2me | Theorems.hex_bb.hex_ee.Thm_GlobalTheory_NewRecip_conj_root
-- name    : GlobalTheory.NewRecip.conj_root
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:45:32.954135+00:00
-- url     : https://prove2.me/theorems/bbeef0b5-3902-5fc2-8254-f9d0f2fcc9de
-- title:
--   New Recip: conj root
-- statement:
--   The New Recip construction uses the conj root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ReciprocityRelaxedSelmerDualSelmerNewPlace.lean#L44-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ReciprocityRelaxedSelmerDualSelmerNewPlace.lean#L44-L57

import Mathlib
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_f8.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleUnramifiedOutsideVanishOnKernel
import Definitions.hex_42.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedRepresentationKillsSmallSubgroupStatement
import Definitions.hex_92.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PairingEquivariantStatement
import Definitions.hex_71.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumInvEqZeroOfUnramifiedCocyclePowStatement
import Definitions.hex_73.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameCupProductInvariantUnramifiedHomStatement
import Definitions.hex_24.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReciprocityRelaxedSelmerDualSelmerNewPlace
import Theorems.hex_41.hex_be.Thm_Formalism_FrobeniusOrbits_Discr_conj_root
import Theorems.hex_43.hex_6f.Thm_Formalism_FrobeniusOrbits_RealCyclotomicSubfield_conj_root

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
  GlobalTheory.ResSel GlobalTheory.StepTwo GlobalTheory.TwistDet GlobalTheory.NewPrime GlobalTheory.Published.PoitouTate GlobalTheory.AntiRamConj GlobalTheory.UnramCocycle
open GlobalTheory GlobalTheory.NewRecip
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] {l : ℕ} [Fact l.Prime] {n : ℕ}
omit [NumberField F]

theorem GlobalTheory.NewRecip.conj_root {c : Ω ≃+* Ω} (hc : IsCMConjOm F Ω c) {ζ : Ω} (hζ : IsPrimitiveRoot ζ (l ^ n)) :
    c ζ = ζ ^ (-1 : ZMod (l ^ n)).val := by sorry
