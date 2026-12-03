-- Prove2me | Theorems.hex_91.hex_67.Thm_P2M_Formalism_MainNotions_N_K_Topo_int_R__bbf1e93c61eb
-- name    : P2M_Formalism_MainNotions_N_K_Topo_int_R__bbf1e93c61eb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:38:16.321049+00:00
-- url     : https://prove2.me/theorems/9167a734-2b54-582e-89d6-9b9a4ce3e486
-- title:
--   P2 M Formalism Main Notions N K Topo int R  bbf1e93c61eb: P2 M Formalism Main Notions N K Topo int R  bbf1e93c61eb
-- statement:
--   The P2 M Formalism Main Notions N K Topo int R  bbf1e93c61eb construction uses the P2 M Formalism Main Notions N K Topo int R  bbf1e93c61eb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/ExistsWildInertiaCyclotomicGenerator.lean#L202-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/ExistsWildInertiaCyclotomicGenerator.lean#L202-L215

import Definitions.hex_90.hex_e4.Def_Formalism_AdmissibleDesigns_NonemptyPl
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_12.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteExtensionTopology_AddPreservesExpCongruence
import Definitions.hex_3b.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteExtensionTopology_ExpCongruenceExtendsToSum
import Definitions.hex_0c.hex_98.Def_Formalism_AdicCompletionExports_AdicCompleteRingEquiv_IsAdicCompleteOfRingEquiv
import Definitions.hex_83.hex_96.Def_Development_AutomorphicArithmetic_CyclotomicBounds_FactorizationConductorLeLocalLevel
import Definitions.hex_e7.hex_33.Def_Formalism_AdmissibleDesigns_ExistsWildInertiaCyclotomicGenerator
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
set_option linter.style.haveILetI false
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Topo
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.MainNotions Formalism.MainNotions.N
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff FracTop IsFGTop)
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData RingDef)
open Formalism.NG (uElt)
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {X d G : Type} [Finite X]
  [Fintype d] [DecidableEq d] [Group G] {t : ℕ} {bl : d → Fin (t + 1)} {T : Subalgebra O (X → O)}
  {r₀ : G →* (X → Matrix d d O)} {π : X} {χ₁ ε : G →* Oˣ} {g₀ : G} {eB e₁ s : X → Matrix d d O}
  {Dd : RingData O X d G t bl}

theorem P2M_Formalism_MainNotions_N_K_Topo_int_R__bbf1e93c61eb (hD : RingDef O T r₀ π χ₁ ε g₀ eB e₁ s Dd) :
    ∀ a ∈ Dd.R', ∀ x' i j, ∃ c : O, algebraMap O (FractionRing O) c = a x' i j := by sorry

alias «Formalism».«MainNotions».«N».«K».«Topo».«int_R'» := P2M_Formalism_MainNotions_N_K_Topo_int_R__bbf1e93c61eb
