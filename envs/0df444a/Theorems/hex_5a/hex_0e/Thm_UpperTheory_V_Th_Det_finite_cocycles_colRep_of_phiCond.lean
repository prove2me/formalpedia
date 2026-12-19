-- Prove2me | Theorems.hex_5a.hex_0e.Thm_UpperTheory_V_Th_Det_finite_cocycles_colRep_of_phiCond
-- name    : UpperTheory.V.Th.Det.finite_cocycles_colRep_of_phiCond
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T15:21:58.058596+00:00
-- url     : https://prove2.me/theorems/5a0efc9e-ae37-5b2c-a7a0-4a81e9a60581
-- title:
--   Det: finite cocycles col Rep of phi Cond
-- statement:
--   The Det construction uses the finite cocycles col Rep of phi Cond property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/CharacteristicPolynomials/FiniteCocyclesColRepOfPhiCond.lean#L67-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/CharacteristicPolynomials/FiniteCocyclesColRepOfPhiCond.lean#L67-L125

import Definitions.hex_00.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_CharacteristicPolynomials_ContinuousCocyclesFgIntegralOfPhiCond
import Definitions.hex_d7.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_CharacteristicPolynomials_CocField
import Definitions.hex_09.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_EigenbasisLifts_IntModel
import Definitions.hex_85.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_FiniteCohomology
import Definitions.hex_57.hex_a6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_CharacteristicPolynomials_FiniteCocyclesColRepOfPhiCond
import Theorems.hex_c1.hex_dd.Thm_Formalism_FourierDecayAlt_P_Qx5_Z1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing Polynomial Matrix UpperTheory.V UpperTheory.V.HV UpperTheory.V.Alg GlobalTheory.GalOfCusp

theorem UpperTheory.V.Th.Det.finite_cocycles_colRep_of_phiCond :
    ∀ {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {m : ℕ} (σ : G →* GL (Fin m) (Qbar l)), PhiCond G l → Continuous σ → Module.Finite (Qbar l) (Z1 (Loc.colRep σ)) := by sorry
