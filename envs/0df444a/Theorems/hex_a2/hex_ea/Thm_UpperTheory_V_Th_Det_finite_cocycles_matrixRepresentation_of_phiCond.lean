-- Prove2me | Theorems.hex_a2.hex_ea.Thm_UpperTheory_V_Th_Det_finite_cocycles_matrixRepresentation_of_phiCond
-- name    : UpperTheory.V.Th.Det.finite_cocycles_matrixRepresentation_of_phiCond
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T16:01:48.30931+00:00
-- url     : https://prove2.me/theorems/a2eabb69-50cc-5570-9990-e1506032bb47
-- title:
--   Det: finite cocycles matrix Representation of phi Cond
-- statement:
--   The Det construction uses the finite cocycles matrix Representation of phi Cond property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/CharacteristicPolynomials/FiniteCocyclesMatrixRepresentationOfPhiCond.lean#L55-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/CharacteristicPolynomials/FiniteCocyclesMatrixRepresentationOfPhiCond.lean#L55-L82

import Definitions.hex_57.hex_a6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_CharacteristicPolynomials_FiniteCocyclesColRepOfPhiCond
import Definitions.hex_c0.hex_fd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_CharacteristicPolynomials_FiniteCocyclesMatrixRepresentationOfPhiCond
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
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

theorem UpperTheory.V.Th.Det.finite_cocycles_matrixRepresentation_of_phiCond :
    ∀ {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {n : ℕ} (R : Representation (Qbar l) G (Matrix (Fin n) (Fin n) (Qbar l))), PhiCond G l → (∀ X, Continuous fun g => R g X) → Module.Finite (Qbar l) (Z1 R) := by sorry
